//! Cursor queries at default-script assignments, including spliced sections.
use crate::{DATA_START_ORDER, Orders, default_order, inserted_position, known_order, target_order};
use bald_elf_types::{Arch, SHF_ALLOC, SHF_TLS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_script_inserts::groups_at;
use bald_script_sections::Sections;
use std::cell::OnceCell;

pub struct Bounds {
    pub file: u64,
    pub bss: u64,
    pub image: u64,
    sdata: u64,
    bss_end: u64,
    owners: [Option<OutputSectionId>; 5],
}
impl Bounds {
    pub fn owner(&self, name: &[u8]) -> Option<OutputSectionId> {
        self.owners[match name {
            b"_edata" | b"edata" => 0,
            b"_end" | b"end" | b"__BSS_END__" | b"__end__" => 2,
            b"__SDATA_BEGIN__" => 3,
            b"__bss_end__" | b"_bss_end__" => 4,
            _ => return None,
        }]
    }
    pub fn value(&self, name: &[u8]) -> Option<u64> {
        Some(match name {
            b"__SDATA_BEGIN__" => self.sdata,
            b"__BSS_END__" | b"__end__" => self.image,
            b"__bss_end__" | b"_bss_end__" => self.bss_end,
            _ => return None,
        })
    }
}
/// Statement phases: leading INSERT, output, trailing plain assignments,
/// trailing INSERT. The next dot assignment runs after all four phases.
pub fn evaluate(
    script: Option<&Sections>,
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    arch: Arch,
    (base, alignment, skew, bss_alignment): (u64, u64, bool, u64),
) -> Option<Box<Bounds>> {
    let script = script.filter(|script| {
        !script.lld && !script.owns_addresses() && script.inserts.iter().any(|insert| insert.anchor().is_some())
    })?;
    let rank = |name: &[u8]| u32::from(default_order(name, 0, 0));
    // x86 assigns _edata after .data1, before its trailing INSERTs.
    let file_rank = rank(file_statement(arch));
    let bss_rank = rank(bss_statement(arch));
    let cutoffs = [
        if arch == Arch::S390x { rank(b".bss") * 4 + 1 } else { file_rank * 4 + 3 },
        bss_rank * 4 + 1,
        rank(b".ldata") * 4 + 4,
        rank(b".sdata") * 4 + 1,
        rank(b".bss") * 4 + 3,
    ];
    let mut previous: [Option<(u32, OutputSectionId)>; 5] = [None; 5];
    let mut owners = [None; 5];
    let mut values = [base; 5];
    let mut next_bss: Option<(u32, u64)> = None;
    // The final order omits dropped .bss, but its input alignment remains
    // visible to s390x's ALIGNOF(NEXT_SECTION) before __bss_start.
    let bss_alignment = if arch == Arch::S390x { bss_alignment.max(2) } else { 1 };
    // Compute every statement cursor together. Each output's INSERT ancestry
    // is resolved once, with no temporary event allocation or repeated scans.
    let addressed = if script.has_output_addresses()
        || script.commands().iter().any(|c| c.output().is_some_and(|o| o.align.is_some()))
    {
        outputs
    } else {
        &[]
    };
    let removed_addresses = addressed.iter().enumerate().filter_map(|(index, output)| {
        let id = OutputSectionId::from_usize_unchecked(index);
        (empty_address(script, output) && !order.contains(&id)).then_some((id, true))
    });
    let orders = Orders::default();
    for (id, removed) in order.iter().copied().map(|id| (id, false)).chain(removed_addresses) {
        let output = &outputs[id];
        if output.flags & SHF_ALLOC == 0 && !empty_address(script, output)
            || !contributes_cursor(script, output)
            || output.flags & SHF_TLS != 0 && output.is_nobits()
        {
            continue;
        }
        let key = output_key(output, arch, script, |name| {
            known_order(&orders, name, || ordinary_order(outputs, name, arch, script))
        });
        for i in 0..cutoffs.len() {
            if key < cutoffs[i]
                && !(i == 4 && behind_bss_end(output, key))
                && previous[i].is_none_or(|(last, owner)| {
                    key >= last && (!removed || key != last || !earlier_in_group(script, output, &outputs[owner]))
                })
            {
                previous[i] = Some((key, id));
                if !removed {
                    owners[i] = Some(id);
                }
                values[i] = output.addr + output.size;
            }
        }
        if key >= cutoffs[1] && next_bss.is_none_or(|(next, _)| key < next) {
            next_bss = Some((key, output.align.max(1)));
        }
    }
    for i in 0..cutoffs.len() {
        if previous[i].is_none_or(|(key, _)| key < u32::from(DATA_START_ORDER) * 4) && cutoffs[i] >= rank(b".data") * 4
        {
            let value = values[i];
            values[i] = value.next_multiple_of(alignment.max(1)) + if skew { value % alignment.max(1) } else { 0 };
        }
    }
    values[1] = values[1].next_multiple_of(next_bss.map_or(bss_alignment, |(_, align)| align.max(bss_alignment)));
    if arch == Arch::S390x {
        // s390x aligns dot before assigning _edata, after trailing INSERTs.
        values[0] = values[0].next_multiple_of(2);
    }
    values[2] = values[2].next_multiple_of(arch.word_size());
    Some(Box::new(Bounds {
        file: values[0],
        bss: values[1],
        image: values[2],
        sdata: values[3],
        bss_end: values[4],
        owners,
    }))
}

/// The outputs that can move the cursor of [`replay_assignments`], by their
/// place among the default statements and then in output order.
#[derive(Default)]
pub struct ReplayKeys {
    keys: Vec<(u32, OutputSectionId)>,
    bss: Vec<OutputSectionId>,
}
impl ReplayKeys {
    fn new(
        script: &Sections,
        outputs: &[OutputSection],
        order: &[OutputSectionId],
        arch: Arch,
        existing: impl Fn(&[u8]) -> Option<u16>,
    ) -> Self {
        let mut keys: Vec<_> = (order.iter().copied())
            .filter(|&id| {
                let output = &outputs[id];
                output.flags & SHF_ALLOC != 0 && !(output.is_nobits() && output.flags & SHF_TLS != 0)
            })
            .map(|id| (output_key(&outputs[id], arch, script, &existing), id))
            .collect();
        keys.sort_by_key(|&(key, _)| key);
        let bss = if arch == Arch::S390x {
            order.iter().copied().filter(|&id| outputs[id].name.as_ref() == b".bss").collect()
        } else {
            Vec::new()
        };
        Self { keys, bss }
    }
}

/// Replay assignments after a group's final location-counter command. `keys`
/// is shared by the calls of one pass, which changes only sizes, addresses
/// and alignments of the outputs.
pub fn replay_assignments(
    script: &Sections,
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    arch: Arch,
    (command, dot): (usize, u64),
    (page, skew): (u64, bool),
    (keys, values): (&OnceCell<ReplayKeys>, &mut rustc_hash::FxHashMap<Vec<u8>, u64>),
) {
    if script.lld {
        return;
    }
    let Some((_, _, range)) = groups_at(script, command).next() else { return };
    if script.commands()[command + 1..range.end].iter().any(|c| matches!(c, bald_script_sections::Command::Output(_))) {
        return;
    }
    let sbss = std::cell::LazyCell::new(|| ordinary_order(outputs, b".sbss", arch, script));
    let existing = |name: &[u8]| if name == b".sbss" { *sbss } else { None };
    let Some(start) = inserted_position(script, arch, command, existing).map(insert_key) else { return };
    // Replay each default assignment only when it follows the splice. A
    // surviving output resets the cursor to its end, including its alignment.
    let r = |name: &[u8]| u32::from(default_order(name, 0, 0)) * 4;
    let file = if arch == Arch::S390x { r(b".bss") + 1 } else { r(file_statement(arch)) + 3 };
    let bss = r(bss_statement(arch)) + 1;
    let queries = [
        (&[b"_edata".as_slice(), b"edata"][..], file, if arch == Arch::S390x { 2 } else { 1 }),
        (&[b"__bss_start".as_slice(), b"__bss_start__"][..], bss, if arch == Arch::S390x { 2 } else { 1 }),
        (&[b"__SDATA_BEGIN__".as_slice()][..], r(b".sdata") + 1, 1),
        (&[b"__bss_end__".as_slice(), b"_bss_end__"][..], r(b".bss") + 3, arch.word_size()),
        (&[b"_end".as_slice(), b"end", b"__end__", b"__BSS_END__"][..], r(b".ldata") + 4, arch.word_size()),
    ];
    let ReplayKeys { keys, bss: own_bss } =
        keys.get_or_init(|| ReplayKeys::new(script, outputs, order, arch, existing));
    let before = |cutoff| keys.partition_point(|&(key, _)| key < cutoff);
    let contributes = |&&(_, id): &&(u32, OutputSectionId)| contributes_cursor(script, &outputs[id]);
    let next_bss = keys[before(bss)..].iter().find(contributes).map(|&(_, id)| outputs[id].align.max(1));
    let bss_alignment = if arch == Arch::S390x { 2 } else { 1 };
    let bss_alignment = own_bss.iter().map(|&id| outputs[id].align).fold(bss_alignment, u64::max);
    for (index, (names, cutoff, align)) in queries.into_iter().enumerate() {
        if start >= cutoff {
            continue;
        }
        // The last output of the last statement between the splice and the assignment.
        let last = keys[..before(cutoff)].iter().rev().take_while(|&&(key, _)| key > start).find(|entry| {
            contributes(entry) && !(names[0] == b"__bss_end__" && behind_bss_end(&outputs[entry.1], entry.0))
        });
        let (key, mut value) = last.map_or((start, dot), |&(key, id)| (key, outputs[id].addr + outputs[id].size));
        if key < u32::from(DATA_START_ORDER) * 4 && cutoff >= r(b".data") {
            value = value.next_multiple_of(page.max(1)) + if skew { value % page.max(1) } else { 0 };
        }
        let align = if index == 1 { next_bss.map_or(bss_alignment, |next| next.max(bss_alignment)) } else { align };
        let value = value.next_multiple_of(align);
        for &name in names {
            if name[0] == b'_' || !script.assigns(name) {
                values.insert(name.to_vec(), value);
            }
        }
    }
}

// These GNU scripts assign __bss_start before their small zero-fill inputs;
// the other targets assign it immediately before .bss, after any BEFORE splice.
fn bss_statement(arch: Arch) -> &'static [u8] {
    if arch.is_riscv() || arch.is_loongarch() || arch == Arch::Ppc32 || arch.is_sh4() { b".sbss" } else { b".bss" }
}

fn file_statement(arch: Arch) -> &'static [u8] {
    if arch.is_x86_family() { b".data1" } else { b".sdata" }
}

/// `__bss_end__` directly follows `.bss`, ahead of the orphans GNU ld places there.
fn behind_bss_end(output: &OutputSection, key: u32) -> bool {
    output.script_index().is_none() && key / 4 == default_order(b".bss", 0, 0).into() && output.name.as_ref() != b".bss"
}

/// Default descriptions hosting the small sections that are orphans on x86.
/// The NOBITS rule also covers other targets without a small-BSS statement.
pub fn orphan_host(output: &OutputSection, arch: Arch) -> Option<&'static [u8]> {
    if output.script_index().is_some() || output.flags & (SHF_ALLOC | SHF_TLS) != SHF_ALLOC {
        return None;
    }
    match output.name.as_ref() {
        b".sbss" if output.is_nobits() && !crate::default_anchor(arch, b".sbss") => Some(b".bss"),
        b".sdata"
            if arch.is_x86_family()
                && !output.is_nobits()
                && output.flags & (bald_elf_types::SHF_WRITE | bald_elf_types::SHF_EXECINSTR)
                    == bald_elf_types::SHF_WRITE =>
        {
            Some(b".data")
        }
        _ => None,
    }
}

fn ordinary_order(outputs: &[OutputSection], name: &[u8], arch: Arch, script: &Sections) -> Option<u16> {
    outputs
        .iter()
        .find(|s| s.name.as_ref() == name && s.script_index().is_none())
        .map(|s| statement_order(s, arch, (!script.lld).then_some(script.z.now && !script.z.norelro)))
}

/// An orphan follows its host but precedes the next default statement.
fn statement_order(output: &OutputSection, arch: Arch, now: Option<bool>) -> u16 {
    if output.flags & SHF_TLS != 0
        && output.is_nobits()
        && output.script_index().is_none()
        && output.name.as_ref() != b".tbss"
    {
        // GNU places TLS orphans by the `.tdata` statement when no `.tbss`
        // output holds a section to follow. With one, the anchors that could
        // tell the two apart split the TLS block, which GNU refuses.
        return target_order(arch, now, b".tdata", output.flags, bald_elf_types::SHT_PROGBITS);
    }
    orphan_host(output, arch).map_or_else(
        || target_order(arch, now, &output.name, output.flags, output.sh_type),
        |host| default_order(host, output.flags, output.sh_type) + 1,
    )
}

/// The first default output following a missing INSERT anchor.
pub fn follows_statement(
    output: &OutputSection,
    arch: Arch,
    now: Option<bool>,
    anchor: &[u8],
    rank: u16,
    after: bool,
) -> bool {
    // AFTER an empty statement follows its orphans too; BEFORE precedes them,
    // including the orphans GNU places after the statement by their flags.
    let order = statement_order(output, arch, now);
    !(after && orphan_host(output, arch) == Some(anchor)) && (order > rank || !after && order == rank)
}

/// Same-statement orphans precede a trailing AFTER fragment.
pub fn belongs_to_statement(output: &OutputSection, arch: Arch, now: Option<bool>, anchor: &[u8], rank: u16) -> bool {
    target_order(arch, now, &output.name, output.flags, output.sh_type) == rank
        || orphan_host(output, arch) == Some(anchor)
}

fn insert_key((rank, after): (u16, bool)) -> u32 {
    u32::from(rank) * 4 + if after { 3 } else { 0 }
}

fn output_key(output: &OutputSection, arch: Arch, script: &Sections, existing: impl Fn(&[u8]) -> Option<u16>) -> u32 {
    if let Some(position) = output.script_index().and_then(|index| inserted_position(script, arch, index, existing)) {
        return insert_key(position);
    }
    let now = (!script.lld).then_some(script.z.now && !script.z.norelro);
    let rank = orphan_host(output, arch).map_or_else(
        || target_order(arch, now, &output.name, output.flags, output.sh_type),
        |host| default_order(host, output.flags, output.sh_type),
    );
    // Orphans share their host's output phase, in physical encounter order.
    u32::from(rank) * 4 + 1
}

// Kept zero-sized inputs still align dot. Removed GNU labels only acquire
// an address and must not advance the default assignments' logical cursor.
fn contributes_cursor(script: &Sections, output: &OutputSection) -> bool {
    output.size != 0
        || output.inputs.any() && !crate::empty_label(Some(script), output)
        || empty_address(script, output)
}

// An empty addressed description can disappear from the section table while
// its evaluated address still advances the default script's counter.
fn empty_address(script: &Sections, output: &OutputSection) -> bool {
    output.size == 0
        && output.script_index().is_some_and(|command| {
            script.commands()[command].output().is_some_and(|description| {
                (description.addr.is_some() || description.align.is_some())
                    && description
                        .body
                        .iter()
                        .any(|item| matches!(item, bald_script_sections::SecCommand::Assign(a) if !a.is_dot()))
            })
        })
}
fn earlier_in_group(script: &Sections, output: &OutputSection, previous: &OutputSection) -> bool {
    let (Some(command), Some(previous)) = (output.script_index(), previous.script_index()) else { return false };
    command < previous && groups_at(script, command).any(|(_, _, range)| range.contains(&previous))
}
