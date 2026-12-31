//! The branch relocations of a laid-out image that range-extension thunks
//! may serve: each one's site and target, found again in another layout.

use bald_elf_arm::branch::{ThunkTarget, is_thunk_reloc, place_state, thunk_target};
use bald_elf_arm::{R_ARM_CALL, R_ARM_JUMP24, R_ARM_PC24, R_ARM_PLT32};
use bald_elf_types::{R_AARCH64_CALL26, R_AARCH64_JUMP26, R_AARCH64_PLT32, SHF_EXECINSTR};
use bald_got_key::{GotEntry, GotTarget};
use bald_id::NonMaxU32;
use bald_input_types::{FileId, FileRef, InputSectionId, SymbolId, SymbolValue};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement};
use bald_layout_types::{DynInfo, Layout};
use bald_resolve_types::{Definition, Resolution};
use bald_veneer_bins::{Call, Origin};
use rayon::prelude::*;

#[derive(Clone, Copy)]
pub struct VeneerLayout<'view, 'link> {
    pub ppc64_thunks: bald_elf_ppc64::ThunkPolicy,
    pub outsecs: &'view [OutputSection],
    pub placements: &'view [&'link mut [Placement]],
    pub values: &'view [&'link [SymbolValue]],
    pub symbol_flags: &'view [&'link [u8]],
    /// A 32-bit ARM link, whose thunks also change state.
    pub arm: Option<bald_elf_arm::branch::BranchContext>,
    pub arm_states: &'view bald_arm_symbol_state::MappedStates,
    /// Resolution distinguishes defined address zero from a weak undefined call.
    pub resolution: Option<&'view Resolution<'link>>,
    /// A ppc64 link, whose calls may need a thunk at any distance too (see
    /// `bald_reloc_scan_ppc64_calls`); the key says which.
    pub ppc64: Option<bald_ppc64_calls::Calls<'view, 'link>>,
    /// A ppc32 link, whose thunks are longer and whose calls may go through
    /// the PLT.
    pub ppc32: Option<bald_reloc_scan_ppc32::calls::Calls<'view, 'link>>,
    /// Imports and shared preemptible exports call their PLT entries; their
    /// veneers must target the same entries even when the symbol address is zero.
    pub shared_plt: Option<SharedPlt<'view, 'link>>,
    /// An executable's zero-valued weak calls can still bind through a PLT.
    pub weak_plt: Option<WeakPlt<'view, 'link>>,
    /// An aarch64 BTI image: a veneer's `br x16` needs a landing pad at its
    /// target (see `bald-veneer-pads`).
    pub bti: bool,
    pub lld: bool,
    /// A planning layout that left eligible locals unvalued (see
    /// `bald_layout_types::SymbolLayout::lazy_locals`).
    pub lazy_locals: Option<bald_layout_local_value::LocalLayout<'view, 'link>>,
}

impl VeneerLayout<'_, '_> {
    pub fn conditional_range(self) -> i64 {
        if self.ppc64.is_some() || self.ppc32.is_some() {
            bald_veneer_bins::PPC64_CONDITIONAL_RANGE
        } else {
            bald_veneer_bins::ARM_CONDITIONAL_RANGE
        }
    }

    /// Keep short veneers in ordinary images. Spans beyond 2 GiB reserve
    /// room for a literal delta, including the possible call-to-stub drift.
    pub fn wide_aarch64(&self, par: &bald_par::Par, calls: &[Vec<Call>]) -> bool {
        // Execute-only veneers sit in the calls' own sections: another
        // execute-only section (lld's `.plt`) holds no island. Millions of
        // calls, usually none that far: test files in parallel.
        let purecode = |c: &Call| self.lld && self.outsecs[c.out_sec].flags & 0x2000_0000 != 0;
        self.ppc64.is_none() && {
            par.iter(calls).any(|calls| calls.iter().any(|c| c.target.abs_diff(c.site) >= 1 << 31 || purecode(c)))
        }
    }

    /// Anchor an insertion independently of provisional script offsets.
    /// LLD keeps a thunk with the inputs before it: past the last input
    /// with payload, an empty orphan input there (after a script's
    /// trailing `_etext = .`) does not take it. Of the inputs at one offset
    /// the anchor is the one `laid_out` accepts (it has contents, and ICF did
    /// not fold it): the bytes at the offset are its own, and landing pads
    /// there go before it too.
    pub fn insertion_anchor(
        &self,
        output: OutputSectionId,
        position: u64,
        laid_out: impl Fn(usize, usize) -> bool,
    ) -> Option<(usize, usize, u64)> {
        let inputs = || {
            self.placements.iter().enumerate().flat_map(move |(file, placements)| {
                (placements.iter().enumerate())
                    .filter(move |(_, p)| p.out_sec.output_section() == Some(output))
                    .map(move |(index, p)| (p.offset, file, index))
            })
        };
        // Only an input at the output's end is empty there for certain.
        let at_end = self.outsecs.get(output.index()).is_some_and(|section| section.size <= position);
        let tail = self.lld && at_end && inputs().all(|(offset, ..)| offset <= position);
        let below = |strict: bool| {
            (inputs().filter(|&(offset, ..)| offset < position || !strict && offset == position))
                .max_by_key(|&(offset, file, index)| (offset, laid_out(file, index)))
                .map(|(offset, file, index)| (file, index, position - offset))
        };
        tail.then(|| below(true)).flatten().or_else(|| below(false))
    }

    /// Anchor an insertion at an edge of a code input: before the input that
    /// starts there, else after the one that ends there. `is_code` accepts
    /// executable inputs that have contents of their own.
    pub fn code_anchor(
        &self,
        output: OutputSectionId,
        position: u64,
        is_code: impl Fn(usize, usize) -> bool,
    ) -> Option<(usize, usize, u64)> {
        (self.placements.iter().enumerate())
            .flat_map(|(file, placements)| placements.iter().enumerate().map(move |(index, p)| (file, index, p)))
            .filter(|(_, _, p)| p.out_sec.output_section() == Some(output) && p.offset <= position)
            .filter(|&(file, index, _)| is_code(file, index))
            .max_by_key(|(_, _, p)| p.offset)
            .map(|(file, index, p)| (file, index, position - p.offset))
    }

    /// The architecture, as a diagnostic names it.
    pub fn arch_name(&self) -> &'static str {
        match (self.arm, &self.ppc32, &self.ppc64) {
            (Some(_), ..) => "ARM",
            (_, Some(_), _) => "ppc32",
            (.., Some(_)) => "ppc64",
            _ => "aarch64",
        }
    }

    /// The last input-section boundary of `output` (or the end of its inputs,
    /// `end`) strictly below `limit`. Planning asks this a few times per group,
    /// so a parallel scan beats collecting and sorting every boundary of a
    /// large section. A boundary off a word (after a Thumb section ending on
    /// a halfword) takes a padded group (see [`group_bytes`]).
    pub fn boundary_below(&self, par: &bald_par::Par, output: OutputSectionId, limit: u64, end: u64) -> Option<u64> {
        par.iter(self.placements)
            .filter_map(|placements| {
                placements
                    .iter()
                    .filter(|placement| placement.out_sec.output_section() == Some(output))
                    .map(|placement| placement.offset)
                    .filter(|&offset| offset < limit)
                    .max()
            })
            .max()
            // After the last section, a Thumb one ending mid-word included: the
            // group starts at the next word, past two bytes of padding.
            .max(Some(end.next_multiple_of(4)).filter(|&end| end < limit))
    }
}

/// The bytes a thunk group of `count` slots of `stride` bytes takes at
/// island-free `position`. ARM thunks start with ARM code, at a word (a
/// section holding them is 8-aligned, as in GNU ld), but an ARM link's
/// Thumb sections may be only 2-byte aligned: a group at a boundary off a
/// word starts at the next one, and 4 bytes in all keep what follows it as
/// aligned as before, where GNU ld's word-aligned stub sections pad.
#[must_use]
pub fn group_bytes(position: u64, count: usize, stride: u64) -> u64 {
    let slots = count as u64 * stride;
    if slots == 0 || position.is_multiple_of(4) { slots } else { slots + 4 }
}

/// Which code sections share addresses with another one, as the members of an
/// OVERLAY do.
#[must_use]
pub fn sharing_addresses(outsecs: &[OutputSection]) -> Vec<bool> {
    let end = |at: usize| outsecs[at].addr + outsecs[at].size;
    let mut code: Vec<usize> = (outsecs.iter().enumerate())
        .filter(|(_, s)| s.flags & SHF_EXECINSTR != 0 && s.size > 0 && !s.is_nobits())
        .map(|(at, _)| at)
        .collect();
    code.sort_unstable_by_key(|&at| outsecs[at].addr);
    let mut shares = vec![false; outsecs.len()];
    // The section that reaches furthest so far. One that ends before it
    // either overlaps it, and is marked, or ends before the next one starts.
    let mut furthest: Option<usize> = None;
    for at in code {
        if let Some(before) = furthest
            && outsecs[at].addr < end(before)
        {
            (shares[at], shares[before]) = (true, true);
        }
        if furthest.is_none_or(|before| end(at) > end(before)) {
            furthest = Some(at);
        }
    }
    shares
}

#[derive(Clone, Copy)]
pub struct SharedPlt<'view, 'link> {
    resolution: &'view Resolution<'link>,
    dynamic: &'view DynInfo,
    shared: bool,
}

impl<'view, 'link> SharedPlt<'view, 'link> {
    /// Dynamic call routing. PPC64 and PPC32 use their own call plans.
    pub fn of(resolution: &'view Resolution<'link>, layout: &'view Layout<'link>) -> Option<Self> {
        let dynamic = layout.dynamic.info.as_ref()?;
        Some(Self { resolution, dynamic, shared: layout.dynamic.shared })
    }

    /// The PLT destination for an import or a shared preemptible export.
    #[inline]
    pub fn entry(&self, outsecs: &[OutputSection], file: usize, global: usize) -> Option<u64> {
        let global = self.resolution.file_globals[file][global];
        // Few globals have PLT entries: ask the small map before reading the
        // (cold, scattered) global for every branch.
        let entry = self.dynamic.plt_addr(outsecs, global)?;
        if !matches!(self.resolution.globals[global.index()].def, Definition::Dynamic { .. })
            && !(self.shared && self.dynamic.metadata.preemptible.contains(&global))
        {
            return None;
        }
        Some(entry)
    }
}

#[derive(Clone, Copy)]
pub struct WeakPlt<'view, 'link> {
    resolution: &'view Resolution<'link>,
    layout: &'view Layout<'link>,
}

impl<'view, 'link> WeakPlt<'view, 'link> {
    pub fn of(resolution: &'view Resolution<'link>, layout: &'view Layout<'link>) -> Option<Self> {
        if !(layout.target.arch.is_aarch64() || layout.target.arch.is_arm()) || layout.dynamic.shared {
            return None;
        }
        layout.dynamic.info.as_ref()?;
        Some(Self { resolution, layout })
    }

    #[cold]
    fn entry(&self, outsecs: &[OutputSection], file: usize, symbol: usize) -> Option<u64> {
        let global = *self.resolution.file_globals.get(file)?.get(symbol)?;
        if !self.resolution.globals.get(global.index())?.is_unbound_weak(self.resolution.values.get(global)) {
            return None;
        }
        self.layout.dynamic.info.as_ref()?.plt_addr(outsecs, global)
    }

    fn kept_tlsdesc(&self, file: usize, symbol: usize) -> bool {
        let global = self.resolution.file_globals[file][symbol];
        self.layout.synthetic.got.get(&GotEntry::TlsDesc(GotTarget::Global(global))).is_some()
    }
}

#[inline]
pub fn in_range(site: u64, target: u64, range: i64) -> bool {
    let distance = target as i128 - site as i128;
    distance >= -(range as i128) && distance < range as i128
}

/// The targets for a walk over all the branches in one layout.
pub struct CallTargets<'view, 'link> {
    layout: VeneerLayout<'view, 'link>,
    /// Global symbols that may use a PLT entry in the planning layout.
    /// A zero bit rules it out. A set bit leaves the decision to SharedPlt.
    plt: Option<Vec<u64>>,
}

impl<'view, 'link> CallTargets<'view, 'link> {
    pub fn new(layout: VeneerLayout<'view, 'link>) -> Self {
        // The preliminary AArch64 link can read global addresses directly
        // from resolution. Most branches use those addresses unchanged.
        let plt = match (layout.lazy_locals, layout.resolution, layout.shared_plt) {
            (Some(_), Some(res), Some(shared))
                if layout.arm.is_none()
                    && layout.ppc32.is_none()
                    && layout.ppc64.is_none()
                    && std::ptr::eq(res, shared.resolution) =>
            {
                let mut bits = vec![0u64; res.globals.len().div_ceil(64)];
                for global in shared.dynamic.metadata.plt_map.keys() {
                    bits[global.index() / 64] |= 1u64 << (global.index() % 64);
                }
                Some(bits)
            }
            _ => None,
        };
        Self { layout, plt }
    }
}

/// Pass each of file `file_idx`'s branches to `push` in relocation order,
/// the order that associates a call with its pessimistic plan after layout
/// changes its address. Storing every branch would be too costly.
pub fn file_calls(
    files: &[FileRef],
    targets: &CallTargets<'_, '_>,
    file_idx: usize,
    mut push: impl FnMut(Call),
) -> anyhow::Result<()> {
    visit(files, targets, file_idx, 0, |call| push(call.expect("zero near range")))
}

/// Keep the same relocation order as `file_calls`. For B and BL within
/// `near_limit`, count the call but skip recording its origin and testing
/// it for other architectures' ranges.
pub fn plan_calls(
    files: &[FileRef],
    targets: &CallTargets<'_, '_>,
    file_idx: usize,
    reach: bald_veneer_bins::BranchReach,
    near_limit: u64,
) -> anyhow::Result<bald_veneer_bins::FileWalk> {
    debug_assert!(near_limit <= reach.ordinary() as u64);
    let mut walk = bald_veneer_bins::FileWalk {
        count: 0,
        far: Vec::new(),
        out_of_range: false,
        short: false,
        exact: true,
        outputs: Vec::new(),
    };
    visit(files, targets, file_idx, near_limit, |call| match call {
        Some(call) => walk.observe(call, reach, near_limit, near_limit != 0),
        None => walk.count += 1,
    })?;
    Ok(walk)
}

// PLT32 uses an unrounded address and a signed byte displacement.
// B and BL compare the normalized instruction address.
#[inline(always)]
fn near_branch(site: u64, target: u64, plt32: bool, limit: u64) -> bool {
    !plt32 && (target & !3).abs_diff(site) < limit
}

fn visit(
    files: &[FileRef],
    targets: &CallTargets<'_, '_>,
    file_idx: usize,
    near_limit: u64,
    mut push: impl FnMut(Option<Call>),
) -> anyhow::Result<()> {
    let layout = targets.layout;
    let obj = &files[file_idx];
    let direct = targets
        .plt
        .as_deref()
        .zip(layout.resolution)
        .filter(|_| bald_layout_local_value::eligible(obj))
        .map(|(bits, res)| (bits, &*res.file_globals[file_idx], &res.values));
    {
        {
            let placements = &layout.placements[file_idx];
            let values = &layout.values[file_idx];
            for (shndx, placement) in placements.iter().enumerate() {
                if placement.out_sec == DROPPED || placement.out_sec == MERGE_SEC || placement.out_sec == EH_FRAME_SEC {
                    continue;
                }
                let out_sec = placement.out_sec.output_section().expect("non-output placements were filtered above");
                let osec = &layout.outsecs[out_sec];
                if osec.flags & SHF_EXECINSTR == 0 {
                    continue;
                }
                let sec_addr = osec.addr + placement.offset;
                if let Some(ppc32) = layout.ppc32 {
                    for rela in obj.relas_for(shndx)? {
                        let rela = &rela;
                        if layout.lld
                            && matches!(
                                rela.rtype(),
                                bald_elf_ppc32::R_PPC_REL14
                                    | bald_elf_ppc32::R_PPC_REL14_BRTAKEN
                                    | bald_elf_ppc32::R_PPC_REL14_BRNTAKEN
                            )
                        {
                            continue;
                        }
                        let Some(addend) = bald_reloc_scan_ppc32::calls::branch_addend(rela) else {
                            continue;
                        };
                        let sym = SymbolId::from_u32(rela.sym()).index();
                        let Some(value) =
                            values.get(sym).and_then(|value| value.get(layout.symbol_flags[file_idx][sym]))
                        else {
                            continue;
                        };
                        if let Some(callee) = ppc32.callee(FileId::from_usize_unchecked(file_idx), obj, rela, value) {
                            push(Some(Call {
                                index: 0,
                                out_sec,
                                site: sec_addr + rela.r_offset,
                                target: callee.wrapping_add_signed(addend),
                                origin: if matches!(
                                    rela.rtype(),
                                    bald_elf_ppc32::R_PPC_REL14
                                        | bald_elf_ppc32::R_PPC_REL14_BRTAKEN
                                        | bald_elf_ppc32::R_PPC_REL14_BRNTAKEN
                                ) {
                                    Origin::UNKNOWN_PPC64_SHORT
                                } else {
                                    Origin::UNKNOWN
                                },
                            }));
                        }
                    }
                    continue;
                }
                if let Some(ppc64) = layout.ppc64 {
                    let section = InputSectionId::from_usize_unchecked(file_idx, shndx);
                    ppc64.with_files(files).from_section(section).section_calls(
                        file_idx,
                        obj,
                        obj.relas_for(shndx)?,
                        |at, target, forced, short| {
                            let site = sec_addr + at;
                            push(Some(Call {
                                index: 0,
                                out_sec,
                                site,
                                target,
                                origin: if short {
                                    Origin::UNKNOWN_PPC64_SHORT
                                } else if forced {
                                    Origin::UNKNOWN_FORCED
                                } else {
                                    Origin::UNKNOWN
                                },
                            }))
                        },
                    )?;
                    continue;
                }
                for rela in obj.relas_for(shndx)? {
                    let rela = &rela;
                    let sym = SymbolId::from_u32(rela.sym()).index();
                    let site = sec_addr + rela.r_offset;
                    let Some(arm) = layout.arm else {
                        let plt32 = layout.lld && rela.rtype() == R_AARCH64_PLT32;
                        if !matches!(rela.rtype(), R_AARCH64_CALL26 | R_AARCH64_JUMP26) && !plt32 {
                            continue;
                        }
                        let lookup = || aarch64_target_raw(&layout, obj, file_idx, shndx, sym, rela.r_addend);
                        // Only nonzero values are final here. A zero may
                        // denote a weak, ignored or deferred reference.
                        let target = if let Some((bits, ids, values)) = direct
                            && sym >= obj.first_global
                            && let Some(&id) = ids.get(sym - obj.first_global)
                            && bits[id.index() / 64] & (1u64 << (id.index() % 64)) == 0
                            && let value = values.get(id).resolved_value()
                            && value != 0
                        {
                            let dest = value.wrapping_add_signed(rela.r_addend);
                            debug_assert_eq!(Some(dest), lookup());
                            dest
                        } else if let Some(dest) = lookup() {
                            dest
                        } else {
                            continue;
                        };
                        if near_branch(site, target, plt32, near_limit) {
                            push(None);
                            continue;
                        }
                        let origin = (u32::try_from(shndx).ok())
                            .zip(u32::try_from(rela.r_offset).ok())
                            .zip(u32::try_from(sym).ok().and_then(NonMaxU32::new))
                            .zip(i32::try_from(rela.r_addend).ok())
                            .map_or(Origin::UNKNOWN, |(((shndx, at), sym), addend)| Origin::Known {
                                shndx,
                                at,
                                sym,
                                addend,
                            });
                        let (target, origin) =
                            if plt32 { (target, Origin::UNKNOWN_AARCH64_PLT32) } else { (target & !3, origin) };
                        push(Some(Call { index: 0, out_sec, site, target, origin }));
                        continue;
                    };
                    // Data relocations cannot request an ARM thunk or need
                    // instruction-state decoding in the branch planner.
                    if !is_thunk_reloc(rela.rtype()) {
                        continue;
                    }
                    let Some(mut value) =
                        values.get(sym).and_then(|value| value.get(layout.symbol_flags[file_idx][sym]))
                    else {
                        continue;
                    };
                    // An ignored strong LLD branch targets the next instruction,
                    // so it cannot need a range or interworking thunk.
                    if value == 0
                        && layout.lld
                        && sym >= obj.first_global
                        && layout.resolution.is_some_and(|resolution| {
                            let id = resolution.file_globals[file_idx][sym - obj.first_global];
                            let (g, value) = (&resolution.globals[id.index()], resolution.values.get(id));
                            g.is_undefined_weak(value) && !g.is_unbound_weak(value)
                        })
                    {
                        continue;
                    }
                    // ARM keeps its pipeline bias for a PLT entry too.
                    let plt = layout.shared_plt.zip(sym.checked_sub(obj.first_global));
                    let plt = plt.and_then(|(plt, at)| plt.entry(layout.outsecs, file_idx, at)).or_else(|| {
                        (value == 0)
                            .then(|| {
                                layout
                                    .weak_plt
                                    .zip(sym.checked_sub(obj.first_global))
                                    .and_then(|(plt, at)| plt.entry(layout.outsecs, file_idx, at))
                            })
                            .flatten()
                    });
                    if let Some(entry) = plt {
                        value = entry;
                    }
                    let place = plt
                        .is_none()
                        .then(|| {
                            bald_arm_symbol_state::place_policy(files, layout.resolution, layout.lld, file_idx, sym)
                        })
                        .flatten()
                        // GNU ld's stub reaches an absolute or script target
                        // in the state its value's Thumb bit names.
                        .filter(|&caller| layout.lld || caller)
                        .map(|caller| {
                            let bytes = obj.section_bytes(shndx).unwrap_or_default();
                            let at = rela.r_offset as usize;
                            let mapped = caller
                                .then(|| layout.arm_states.thumb(files, layout.resolution, file_idx, sym))
                                .flatten();
                            caller
                                && if let Some(thumb) = mapped {
                                    thumb
                                } else if obj.big_endian {
                                    place_state::<true>(bytes, at, rela.rtype())
                                } else {
                                    place_state::<false>(bytes, at, rela.rtype())
                                }
                        });
                    let place = if layout.lld && arm.no_blx && rela.rtype() == bald_elf_arm::R_ARM_THM_CALL {
                        None
                    } else {
                        place
                    };
                    let undef_weak = value == 0
                        && sym >= obj.first_global
                        && layout.resolution.is_some_and(|resolution| {
                            let global = resolution.file_globals[file_idx][sym - obj.first_global];
                            resolution.globals[global.index()].is_unbound_weak(resolution.values.get(global))
                        });
                    let mut arm = arm;
                    if !arm.shared
                        && undef_weak
                        && matches!(rela.rtype(), bald_elf_arm::R_ARM_TLS_CALL | bald_elf_arm::R_ARM_THM_TLS_CALL)
                    {
                        arm.shared =
                            layout.weak_plt.is_some_and(|weak| weak.kept_tlsdesc(file_idx, sym - obj.first_global));
                    }
                    let Some(target) = thunk_target(arm, rela.rtype(), value, rela.r_addend, place, undef_weak) else {
                        continue;
                    };
                    // Direct untyped branches retain the caller's state. A range
                    // thunk in LLD uses the symbol VA's state instead.
                    let target = match target {
                        ThunkTarget::Branch { dest, forced } if layout.lld && place.is_some() => {
                            ThunkTarget::Branch { dest: (dest & !1) | (value & 1), forced }
                        }
                        ThunkTarget::Branch { .. } | ThunkTarget::TlsDesc => target,
                    }
                    .encode();
                    let wide = matches!(rela.rtype(), R_ARM_CALL | R_ARM_JUMP24 | R_ARM_PC24 | R_ARM_PLT32);
                    push(Some(Call {
                        index: 0,
                        out_sec,
                        site,
                        target,
                        origin: if wide {
                            Origin::UNKNOWN_WIDE
                        } else if rela.rtype() == bald_elf_arm::R_ARM_THM_JUMP19 {
                            Origin::UNKNOWN_SHORT
                        } else {
                            Origin::UNKNOWN
                        },
                    }));
                }
            }
        }
    }
    Ok(())
}

/// Symbol `sym` of file `file_idx`'s value, as assigned, or `None` while
/// deferred. A planning layout that left an eligible input unvalued
/// (`lazy_locals`) answers from its tables: a local is never deferred, and a
/// global's value is its resolved one, deferred only as a zero-valued
/// deferred undefined.
#[inline]
fn symbol_value(layout: &VeneerLayout<'_, '_>, obj: &FileRef, file_idx: usize, sym: usize) -> Option<u64> {
    let lazy = match (layout.lazy_locals, layout.resolution) {
        (Some(locals), Some(resolution)) if bald_layout_local_value::eligible(obj) && sym < obj.symbols.len() => {
            Some(if sym < obj.first_global {
                Some(bald_layout_local_value::value(locals, file_idx, obj, sym))
            } else {
                let id = resolution.file_globals[file_idx][sym - obj.first_global];
                let (global, value) = (&resolution.globals[id.index()], resolution.values.get(id));
                let deferred = value.resolved_value() == 0 && matches!(global.def, Definition::DeferredUndef);
                (!deferred).then(|| value.resolved_value())
            })
        }
        _ => None,
    };
    let stored = || layout.values[file_idx].get(sym)?.get(layout.symbol_flags[file_idx][sym]);
    match lazy {
        Some(value) => {
            debug_assert!(!cfg!(debug_assertions) || value == stored());
            value
        }
        None => stored(),
    }
}

/// Where an aarch64 branch of file `file_idx` to its symbol `sym` lands,
/// including the addend when routed through a PLT entry. Low bits are reserved
/// for veneer tags, so normalize the instruction address before tagging it.
#[inline]
pub fn aarch64_target(
    layout: VeneerLayout<'_, '_>,
    obj: &FileRef,
    file_idx: usize,
    section: usize,
    sym: usize,
    addend: i64,
) -> Option<u64> {
    aarch64_target_raw(&layout, obj, file_idx, section, sym, addend).map(|target| target & !3)
}

fn aarch64_target_raw(
    layout: &VeneerLayout<'_, '_>,
    obj: &FileRef,
    file_idx: usize,
    section: usize,
    sym: usize,
    addend: i64,
) -> Option<u64> {
    let value = symbol_value(layout, obj, file_idx, sym);
    if let Some(shared_plt) = layout.shared_plt
        && sym >= obj.first_global
        && value.is_some()
        && let Some(entry) = shared_plt.entry(layout.outsecs, file_idx, sym - obj.first_global)
    {
        return Some(entry.wrapping_add_signed(addend));
    }
    let value = value?;
    if value == 0
        && sym >= obj.first_global
        && obj.sections.get(section)?.sh_flags & SHF_EXECINSTR != 0
        && let Some(weak_plt) = layout.weak_plt
        && let Some(entry) = weak_plt.entry(layout.outsecs, file_idx, sym - obj.first_global)
    {
        return Some(entry.wrapping_add_signed(addend));
    }
    // Unbound weak branches become NOPs; ignored strong LLD branches
    // target the next instruction. Neither needs a range thunk.
    if value == 0
        && sym >= obj.first_global
        && layout.resolution.is_some_and(|resolution| {
            let id = resolution.file_globals[file_idx][sym - obj.first_global];
            let (global, value) = (&resolution.globals[id.index()], resolution.values.get(id));
            global.is_unbound_weak(value) || (layout.lld && global.is_undefined_weak(value))
        })
    {
        return None;
    }
    Some(value.wrapping_add_signed(addend))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Against comparing every pair, over every small arrangement.
    #[test]
    fn sections_share_addresses_exactly_when_some_pair_overlaps() {
        let section = |addr: u64, size: u64, flags: u64| OutputSection {
            name: Box::default(),
            flags,
            sh_type: 1,
            script_command: None,
            align: 1,
            size,
            entsize: 0,
            addr,
            lma: Default::default(),
            offset: Default::default(),
            rank: 0,
            mbind_node: 0,
            inputs: Default::default(),
            script_name_primary: false,
            backend_metadata: Default::default(),
            script_input_policy: Default::default(),
        };
        for case in 0..20_000u64 {
            let mut state = case.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
            let mut next = |below: u64| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state % below
            };
            let sections: Vec<_> = (0..1 + next(6))
                .map(|_| section(next(12), next(6), if next(5) == 0 { 0 } else { SHF_EXECINSTR }))
                .collect();
            let code = |s: &OutputSection| s.flags & SHF_EXECINSTR != 0 && s.size > 0;
            let expected: Vec<bool> = (sections.iter().enumerate())
                .map(|(i, a)| {
                    code(a)
                        && (sections.iter().enumerate())
                            .any(|(j, b)| i != j && code(b) && b.addr < a.addr + a.size && a.addr < b.addr + b.size)
                })
                .collect();
            assert_eq!(sharing_addresses(&sections), expected, "case {case}");
        }
    }

    #[test]
    fn skipping_near_branches_preserves_the_index_of_each_retained_call() {
        use bald_veneer_bins::{BranchReach, FileWalk};
        let reach = BranchReach::for_target(128, false);
        let output = OutputSectionId::from_u32(0);
        let empty =
            || FileWalk { count: 0, far: vec![], out_of_range: false, short: false, exact: true, outputs: vec![] };
        for limit in [0, 112] {
            let (mut reference, mut skipped) = (empty(), empty());
            for site in [0, 128, 384, u64::MAX - 3] {
                for target in (0..544).chain([u64::MAX - 7, u64::MAX]) {
                    let call = Call { index: 0, out_sec: output, site, target: target & !3, origin: Origin::UNKNOWN };
                    reference.observe(call, reach, limit, limit != 0);
                    if near_branch(site, target, false, limit) {
                        skipped.count += 1;
                    } else {
                        skipped.observe(call, reach, limit, limit != 0);
                    }
                    assert!(!near_branch(site, target, true, limit));
                }
            }
            let indices = |walk: &FileWalk| walk.far.iter().map(|call| call.index).collect::<Vec<_>>();
            assert_eq!(indices(&skipped), indices(&reference));
            assert_eq!(skipped.count, reference.count);
            assert_eq!(skipped.outputs, reference.outputs);
            assert_eq!(skipped.out_of_range, reference.out_of_range);
            assert_eq!(skipped.exact, reference.exact);
        }
    }
}
