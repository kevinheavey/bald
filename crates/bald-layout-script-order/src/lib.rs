use bald_layout_insert_contract as insert;
use bald_layout_insert_order as insert_order;
pub mod inputs;
pub mod unwind;
use bald_elf_abi::Phdr;
use bald_elf_types::{Arch, PF_W, PF_X, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_PROGBITS};
use bald_layout_merge_types::{LoadPermissions, OutputSection, OutputSectionId, segment_perm};
use bald_layout_placement::{Placement, Segment};
use bald_layout_script_state::Replayed;
use bald_layout_script_types::MemoryRegionUsage;
use bald_script_expr::eval::SymbolSection;
use bald_script_sections::{Command, Sections};
use rustc_hash::FxHashMap;
pub struct Plan {
    pub segments: Vec<Segment>,
    pub phnum: u64,
    pub headers_size: u64,
    pub file_off: u64,
    pub image_end: u64,
    pub symbols: FxHashMap<Vec<u8>, u64>,
    pub symbol_sections: FxHashMap<Vec<u8>, SymbolSection>,
    pub phdrs: Option<Vec<Phdr>>,
    /// The RELRO region, when the script marked its end with `DATA_SEGMENT_RELRO_END`: (address, size).
    pub relro: Option<(u64, u64)>,
    /// Where the script's own bytes and marks ended up.
    pub replayed: Replayed,
    /// Each MEMORY region and how much of it the link spent, for
    /// `--print-memory-usage`.
    pub regions: Vec<MemoryRegionUsage>,
    /// The first ASSERT that failed. Only the settled image's counts: sizes
    /// from the image's own addresses can still grow (`settle`).
    pub assertion_failure: Option<Vec<u8>>,
    /// See `ScriptLayout::overlap`.
    pub overlap: Option<String>,
}

impl Plan {
    /// Count requested and convergence padding slots beyond the real headers.
    pub fn spare_phdrs(&self, real_extras: u64) -> u64 {
        if self.phdrs.is_some() { 0 } else { self.phnum - self.segments.len() as u64 - real_extras }
    }
}

/// Sort key per output section: script order, with orphans inserted after the
/// last script section they outrank. Non-allocated sections always sort last
/// — address assignment relies on their being a strict suffix, whatever the
/// script says. Field order is the sort precedence.
///
/// `section` is the output section's index — the order its first input
/// appeared in — because that is the order GNU ld keeps orphans in after
/// their anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct OrderKey {
    non_alloc: u8,
    anchor: i64,
    orphan: u8,
    rank: u32,
    section: u32,
}

impl OrderKey {
    fn new<const ORPHAN: u8>(non_alloc: u8, anchor: i64, rank: u32, section: u32) -> Self {
        Self { non_alloc, anchor, orphan: ORPHAN, rank, section }
    }
}

struct ScriptSection<'a> {
    command: i64,
    rank: u32,
    permissions: LoadPermissions,
    name: &'a [u8],
    nobits: bool,
}

/// The anchor of each output section: the script command it follows.
pub fn anchors(keys: &[OrderKey]) -> Vec<i64> {
    keys.iter().map(|key| key.anchor).collect()
}

/// LLD -r walks script descriptions before appending input-order orphans.
/// Their zero-based storage must not change a script's counter or dot owner.
pub fn relocatable_order(sc: &Sections, outsecs: &[OutputSection], order: &mut [OutputSectionId]) -> Vec<i64> {
    order.sort_by_key(|section| {
        let command = outsecs[*section].script_index();
        (command.is_none(), command.unwrap_or(section.index()))
    });
    let last = sc.commands().len() as i64 - 1;
    outsecs.iter().map(|section| section.script_index().map_or(last, |index| index as i64)).collect()
}

/// Which output sections received input sections.
pub fn fed_sections(outsecs: &[OutputSection], placements: &[&mut [Placement]]) -> Vec<bool> {
    // A merged block's inputs name fragment maps, not the section.
    let mut fed: Vec<bool> = outsecs.iter().map(|o| o.inputs.merged()).collect();
    for file in placements {
        for p in file.iter() {
            if let Some(slot) = p.out_sec.output_section().and_then(|s| fed.get_mut(s.index())) {
                *slot = true;
            }
        }
    }
    fed
}

/// Sort keys for the output sections under a replacing script. `fed` says
/// which received input sections; `lld`, for LLD, which empty ones stay.
pub fn order_keys(
    arch: Arch,
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    lld: Option<&bald_script_empty_policy::Retention>,
    input_types: &[(OutputSectionId, u32)],
    input_writable: &[OutputSectionId],
) -> Vec<OrderKey> {
    let mut by_command = vec![None; sc.commands().len()];
    for (index, output) in outsecs.iter().enumerate() {
        if let Some(command) = output.script_index()
            && let Some(slot) = by_command.get_mut(command)
        {
            slot.get_or_insert(OutputSectionId::from_usize_unchecked(index));
        }
    }
    let placed = orphan::positions(sc, outsecs, fed, &by_command, lld, input_types, input_writable, arch);
    // Position, rank and permissions of every section the script names, by
    // the index of the COMMAND that names it — the same index the address
    // walk counts commands by, so an orphan anchored here lands after the
    // assignments that precede its description. Descriptions that collected
    // nothing are included: GNU ld places an orphan relative to the script's
    // text, not only to the sections that survived it, so an empty
    // `.rodata :` still says where read-only orphans belong.
    let description = |ci: usize| sc.commands().get(ci)?.output().filter(|os| !sc.dropped(ci) && !os.overwrite_orphan);
    let script_secs: Vec<ScriptSection<'_>> = (0..sc.commands().len())
        .filter_map(|ci| description(ci).map(|os| (ci as i64, os.name.as_bytes())))
        .map(|(ci, name)| match by_command[ci as usize].map(|index| &outsecs[index]) {
            Some(o) => ScriptSection {
                command: ci,
                rank: u32::from(o.rank),
                permissions: o.perm(),
                name,
                nobits: o.is_nobits(),
            },
            None => {
                let flags = flags_from_name(name);
                ScriptSection {
                    command: ci,
                    rank: section_rank(name, flags, SHT_PROGBITS),
                    permissions: segment_perm(flags),
                    name,
                    nobits: false,
                }
            }
        })
        .collect();
    // Each description's anchor is its own command. No second map from
    // commands to positions in the filtered descriptions is needed.
    drop(by_command);
    outsecs
        .iter()
        .enumerate()
        .map(|(oi, o)| {
            let oi = oi as u32;
            // A counter can allocate storage only once its address is known.
            // Keep such descriptions in script order throughout convergence,
            // and so the empty ones lld keeps for their symbols (allocated
            // only once the walk gives them `lld_empty_header`'s flags).
            let nonalloc = o.flags & SHF_ALLOC == 0
                && !o.script_index().and_then(|index| sc.commands().get(index)).is_some_and(|command| {
                    matches!(command, Command::Output(output)
                    if !output.nonalloc && output.body.iter().any(|item|
                        matches!(item, bald_script_sections::SecCommand::Assign(a)
                            if a.is_dot() || lld.is_some() && o.size == 0 && !a.provide)))
                });
            let nonalloc = nonalloc as u8;
            match o.script_index().filter(|&ci| description(ci).is_some()) {
                Some(command) => OrderKey::new::<0>(nonalloc, command as i64, 0, oi),
                None if lld.is_none() && sc.insert().is_none() && sc.overrides().section(&o.name).is_some() => {
                    OrderKey::new::<1>(nonalloc, sc.commands().len() as i64 - 1, u32::from(o.rank), oi)
                }
                None if let Some((anchor, position)) = placed[oi as usize] => {
                    OrderKey::new::<1>(nonalloc, anchor, position, oi)
                }
                // An orphan follows the last section of its own class — same
                // permissions, no later rank — which is how GNU ld places
                // one, and what keeps the segment count down: a read-only
                // orphan dropped between .data and .bss would split the
                // writable segment in three.
                None => {
                    let perm = o.perm();
                    // GNU ld anchors an orphan on the CANONICAL section for
                    // its class — the one actually named `.text`, `.rodata`,
                    // `.data`, `.bss` — and only falls back to matching
                    // permissions when the script names no such section.
                    // The difference shows up whenever a script has several
                    // sections of one class: the kernel's real-mode script
                    // has `.text`, `.text32` and `.text64`, and its
                    // `pa_ro_end` is taken after the last of them, so an
                    // orphan placed there instead of after `.text` ends up
                    // outside the window the kernel maps executable.
                    let canonical: Option<&'static [u8]> = if o.flags & SHF_ALLOC == 0 {
                        None
                    } else if o.flags & SHF_TLS != 0 {
                        Some(if o.is_nobits() { b".tbss" } else { b".tdata" })
                    } else if perm.bits() & PF_X != 0 {
                        Some(b".text")
                    } else if perm.bits() & PF_W != 0 {
                        Some(if o.is_nobits() { b".bss" } else { b".data" })
                    } else {
                        Some(b".rodata")
                    };
                    if let Some(anchor) = canonical
                        && let Some(section) =
                            script_secs.iter().find(|section| section.name == anchor)
                        // A section with contents still never goes behind a
                        // NOBITS one: the file would have to materialise
                        // everything in between.
                        && !(!o.is_nobits() && section.nobits)
                    {
                        return OrderKey::new::<1>(nonalloc, section.command, u32::from(o.rank), oi);
                    }
                    // A section with contents never goes after a NOBITS one
                    // of its own class: everything between them would have
                    // to be materialised in the file.
                    let contentful = !o.is_nobits();
                    let mut same = script_secs
                        .iter()
                        .filter(|section| section.permissions == perm && !(contentful && section.nobits))
                        .peekable();
                    let first_of_class = same.peek().map(|section| section.command);
                    let after = match first_of_class {
                        Some(first) => same
                            .filter(|section| section.rank <= u32::from(o.rank))
                            .map(|section| section.command)
                            .max()
                            .unwrap_or(first - 1),
                        None => script_secs
                            .iter()
                            .filter(|section| !(contentful && section.nobits))
                            .filter(|section| section.rank <= u32::from(o.rank))
                            .map(|section| section.command)
                            .max()
                            .unwrap_or(-1),
                    };
                    // Never in front of the script's first section: the
                    // location counter has not reached the image yet there,
                    // so an orphan placed before it would land at whatever
                    // address the walk started from.
                    let after = if script_secs.is_empty() { after } else { after.max(script_secs[0].command) };
                    OrderKey::new::<1>(nonalloc, after, u32::from(o.rank), oi)
                }
            }
        })
        .collect()
}

/// Move the script's output sections next to the section its `INSERT`
/// names, keeping them in script order. Everything else keeps the ordinary
/// ranking — an INSERT script adds to the layout, it does not own it. Each
/// INSERT moves its own commands, in turn, as GNU ld applies them.
pub fn insert_order(
    sc: &Sections,
    (arch, separate_code): (Arch, bool),
    outsecs: &[OutputSection],
    order: &mut Vec<OutputSectionId>,
) -> anyhow::Result<()> {
    let group_order = insert_order::group_order(sc, arch)?;
    let groups: Vec<_> = if group_order.len() > 1 { sc.insert_groups().collect() } else { Vec::new() };
    // LLD keeps OVERWRITE_SECTIONS at the built-in place of their name.
    let lead = |ci: usize| !(sc.lld && matches!(&sc.commands()[ci], Command::Output(o) if o.overwrite_orphan));
    let trailing = sc.insert_trailing();
    let (mut leading, rest): (Vec<_>, Vec<_>) =
        order.iter().partition(|&&s| outsecs[s].script_index().is_some_and(|ci| trailing.contains(&ci) && lead(ci)));
    leading.extend(rest);
    *order = leading;
    if group_order.is_empty() {
        return Ok(());
    }
    // The last allocated section the script does not own: no INSERT moves it.
    let unowned = std::cell::LazyCell::new(|| {
        let is_unowned = |output: &OutputSection| output.flags & SHF_ALLOC != 0 && !sc.describes(&output.name);
        order.iter().copied().rfind(|section| is_unowned(&outsecs[*section]))
    });
    let mut sequence = insert_order::sequence::Sequence::new(outsecs, order, group_order.len());
    let mut anchor_ends = Default::default();
    let now = (!sc.lld).then_some(sc.z.now && !sc.z.norelro);
    // Where the groups go whose anchor has no section.
    let mut missing = rustc_hash::FxHashMap::default();
    for &group in group_order.iter() {
        let (ins, commands) =
            if groups.is_empty() { sc.insert_groups().next().unwrap() } else { groups[group].clone() };
        if !sc.lld
            && ins.anchor().is_none()
            && commands.clone().filter_map(|ci| sc.commands()[ci].output()).all(|output| output.ordering_fragment)
        {
            // An ordering fragment changes a builtin description's contents,
            // not its place in the default statement list.
            continue;
        }
        let (anchor, after) = insert_order::effective_anchor(
            sc,
            &commands,
            ins.anchor_bytes(),
            ins.after(),
            |ci| sequence.describes(ci),
            &mut anchor_ends,
        );
        // An orphan's section is not a statement GNU's INSERT can find.
        if !sc.lld {
            insert::require_statement(sc, arch, anchor)?;
        }
        if !sc.lld
            && anchor == b".got.plt"
            && sc.z.now
            // Targets with a separate `.got.plt` keep it in GNU ld 2.44's
            // `-z now` scripts only when neither RELRO nor separate code
            // selects the `.got.plt`-less variant.
            && (!sc.z.norelro
                || separate_code
                || !(arch.is_aarch64()
                    || arch.is_riscv()
                    || arch.is_loongarch()
                    || arch.is_x86_family()))
            && !sc.commands().iter().enumerate().any(|(index, command)| {
                !commands.contains(&index)
                    && matches!(command, Command::Output(output) if output.name.as_bytes() == anchor)
            })
        {
            return Err(bald_error::implementation::literal(".got.plt not found for insert"));
        }
        let statement_rank = insert::anchor_order::<SHT_PROGBITS>(
            (arch, now),
            anchor,
            after,
            sequence.first_named(anchor).map_or_else(|| flags_from_name(anchor), |id| outsecs[id].flags),
        );
        let (anchor, after) = if sc.lld && insert::lld_synthetic(arch, anchor) && !sequence.any_named(anchor, |_| true)
        {
            let (name, flags, kind) = insert::lld_synthetic_header(anchor, sc.z.now);
            let rank = section_rank(name, flags, kind);
            // With read-only data first (`-z noseparate-code`), the data ahead
            // of the code precedes an executable synthetic section as well.
            let is_code = |id: OutputSectionId| outsecs[id].flags & SHF_EXECINSTR != 0;
            *missing.entry((anchor, true)).or_insert_with(|| {
                let mut ahead = flags & SHF_EXECINSTR != 0 && sequence.iter().any(is_code);
                let found = sequence.iter().find(|&id| {
                    ahead &= !is_code(id);
                    let output = &outsecs[id];
                    output.script_index().is_none()
                        && insert::synthetic_precedes(anchor, rank, output.flags, output.rank)
                        && !(ahead && output.flags & SHF_WRITE == 0)
                });
                found.map_or((b"".as_slice(), true), |id| (outsecs[id].name.as_ref(), false))
            })
        } else {
            (anchor, after)
        };
        let (anchor, after) = if !sc.lld
            && insert::default_anchor(arch, anchor)
            && !sequence.any_named(anchor, |output| {
                !insert::duplicate_unwind(anchor)
                    || insert::default_order(&output.name, output.flags, output.sh_type) == statement_rank
            }) {
            // GNU's INSERT moves only the script's sections, and these are not.
            let next = |rank| {
                let found = sequence.iter().find(|&id| {
                    let output = &outsecs[id];
                    output.script_index().is_none()
                        && insert::bounds::follows_statement(output, arch, now, anchor, rank, after)
                });
                found.map_or((b"".as_slice(), true), |id| (outsecs[id].name.as_ref(), false))
            };
            if sequence.any_named(anchor, |_| true) {
                next(statement_rank)
            } else {
                *missing.entry((anchor, after)).or_insert_with(|| next(statement_rank))
            }
        } else {
            (anchor, after)
        };
        let Some(at) = (if anchor.is_empty() { *unowned } else { sequence.last_named(anchor) }) else {
            insert::validate(sc, arch, anchor, commands.clone())?;
            if !anchor.is_empty() && !insert::permits_absent(sc, arch, anchor) && !insert::moves_nothing(sc, commands) {
                return Err(bald_error::implementation::message(format!(
                    "cannot INSERT: section {} not found",
                    String::from_utf8_lossy(anchor)
                )));
            }
            continue;
        };
        // ld.lld moves a linker-made section with the description of its name.
        let moves = |section: OutputSectionId| {
            let output = &outsecs[section];
            output.script_index().is_some_and(|index| commands.contains(&index))
                || sc.lld
                    && output.linker_made(&output.name)
                    && commands.clone().any(|index| {
                        matches!(&sc.commands()[index], Command::Output(command)
                            if !command.ordering_fragment && command.name.as_bytes() == output.name.as_ref())
                    })
        };
        // A default-script anchor may also be owned by this group. Replace its
        // position with the whole group in script order, for BEFORE and AFTER.
        let own_anchor = moves(at)
            .then(|| sequence.iter().take_while(|&section| section != at).filter(|&section| !moves(section)).count());
        if own_anchor.is_some() {
            insert::validate(sc, arch, anchor, commands.clone())?;
        }
        let mut moved: Vec<OutputSectionId> = Vec::new();
        for command in commands
            .filter(|&index| matches!(&sc.commands()[index], Command::Output(output) if !output.ordering_fragment))
        {
            if let Some(section) = sequence.first_of(command) {
                sequence.remove(section);
                moved.push(section);
            }
            if let (true, Command::Output(output)) = (sc.lld, &sc.commands()[command])
                && let Some(section) = sequence.linker_made(output.name.as_bytes())
            {
                sequence.remove(section);
                moved.push(section);
                missing.clear();
            }
        }
        if sc.lld && moved.iter().any(|&section| outsecs[section].flags & SHF_EXECINSTR != 0) {
            missing.clear();
        }
        let mut place = match own_anchor {
            Some(0) => sequence.start(),
            Some(count) => sequence.iter().nth(count - 1).map_or(sequence.start(), |section| section.index()),
            None if after => at.index(),
            None => sequence.before(at.index()),
        };
        // GNU attaches same-statement orphans before an AFTER fragment.
        // Keep the physical order consistent with the default cursor queries.
        if !sc.lld && after && own_anchor.is_none() && insert::default_anchor(arch, anchor) {
            while let Some(section) = sequence.after(place).filter(|&section| {
                let output = &outsecs[section];
                output.script_index().is_none()
                    && insert::bounds::belongs_to_statement(output, arch, now, anchor, statement_rank)
            }) {
                place = section.index();
            }
        }
        for section in moved {
            sequence.insert_after(place, section);
            place = section.index();
        }
    }
    *order = sequence.iter().collect();
    Ok(())
}

/// What a section of this name would hold, for the descriptions a script
/// writes that end up empty: their names are how the author said what
/// belongs there, and an orphan still has to be placed against them.
fn flags_from_name(name: &[u8]) -> u64 {
    let is = |p: &[u8]| name == p || (name.starts_with(p) && name.get(p.len()) == Some(&b'.'));
    if is(b".text") || is(b".init") || is(b".fini") || is(b".plt") || is(b".iplt") {
        SHF_ALLOC | SHF_EXECINSTR
    } else if is(b".data")
        || is(b".bss")
        || is(b".got")
        || is(b".sdata")
        || is(b".sbss")
        || is(b".dynamic")
        || is(b".init_array")
        || is(b".fini_array")
        || is(b".preinit_array")
        || is(b".ctors")
        || is(b".dtors")
        || is(b".tdata")
        || is(b".tbss")
    {
        SHF_ALLOC | SHF_WRITE
    } else {
        SHF_ALLOC
    }
}
pub mod events;
use bald_layout_script_orphans as orphan;
pub mod rank;
use rank::section_rank;

/// A positional cursor assignment must place the sections it adds, even when
/// their address is ALIGN(.) rather than a fixed address. Built-in sections
/// retain the snapshot addresses; only the appended descriptions use this dot.
pub fn owns_addresses(script: &Sections, outputs: &[OutputSection]) -> bool {
    if bald_script_inserts::default_overwrite(script) && bald_script_inserts::needs_reflow(script) {
        return false;
    }
    if script.owns_addresses() {
        return true;
    }
    if !script.default_precedes {
        return false;
    }
    let cursor =
        script.commands().iter().any(|command| matches!(command, Command::Assign(assignment) if assignment.is_dot()));
    let address = |command: usize| {
        script.command_owns_address(command)
            || matches!(&script.commands()[command], Command::Output(output)
                if !output.overwrite_orphan)
    };
    (cursor
        || script.has_output_addresses()
        || script.commands().iter().enumerate().any(|(command, _)| address(command)))
        && outputs.iter().any(|output| {
            output.flags & SHF_ALLOC != 0 && output.script_index().is_some_and(|command| cursor || address(command))
        })
}
