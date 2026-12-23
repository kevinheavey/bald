//! BTI landing pads for aarch64 range-extension veneers.
//!
//! A veneer reaches its target with `br x16`, which in a BTI image must land
//! on a landing pad (`bti c`, `paciasp`, ...). Compilers leave the pad off
//! functions only ever called directly (static functions, and the many that
//! LTO internalizes), so a veneer to one would fault. As lld does, such a veneer
//! branches instead to a pad, `bti c; b target`, in a group placed just
//! before the target's input section, where the `b` reaches (or, for a
//! target more than 127MiB into it, just after it).
//!
//! Pads are planned with the veneers, pessimistically, for the target of
//! every branch that may need a veneer, and are kept as island-free offsets
//! so they survive relayout; routing then keeps the ones veneers use.

use anyhow::Result;
use bald_aarch64_encoding::is_landing_pad;
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR};
use bald_input_types::FileRef;
use bald_layout_merge_types::OutputSectionId;
use bald_veneer_calls::VeneerLayout;
use rayon::prelude::*;

/// A pad's slot: `bti c; b target`, then two `nop`s, like a veneer's.
pub const PAD_SIZE: u64 = 16;
/// How far from its target a pad's group may be: a `b`'s ±128MiB, less room
/// for the rest of the group and the alignment of the input it precedes.
const PAD_REACH: u64 = (1 << 27) - (1 << 20);
/// Set in a `Veneer`'s target to say the stub is a pad (`bti c; b target`)
/// rather than a veneer; aarch64 code addresses keep it clear.
pub const PAD_TAG: u64 = 1;

/// An input section and an offset into it: file, section, offset.
pub type InputOffset = (usize, usize, u64);

/// A pad's target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PadTarget {
    /// Its island-free offset in the output section.
    pub offset: u64,
    /// The input holding it.
    pub input: InputOffset,
}

/// The input section a scripted output's pad group goes with. The script's
/// body, replayed around the islands, can move inputs by other amounts than
/// the islands' sizes (`. = ALIGN(4096)`): only the inputs' final placements
/// tell where the pads are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PadAnchor {
    /// The input the group precedes, at offset 0, or follows, at its end.
    pub input: InputOffset,
    /// Bytes of erratum stubs between the group and the input it precedes.
    pub stubs: u64,
}

/// The pads before one input section (or after an output's last).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PadGroup {
    /// Island-free offset of the input section the group precedes.
    pub position: u64,
    /// Where a script's body lays the group out; `None` without one.
    pub anchor: Option<PadAnchor>,
    /// One pad each, by ascending offset.
    pub targets: Vec<PadTarget>,
}

/// A pad to make: its output section, its group's position and anchor, and
/// its target.
type Found = (OutputSectionId, u64, Option<PadAnchor>, PadTarget);

/// One output section's pad groups.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PadSection {
    pub output: OutputSectionId,
    /// The output section's alignment, to which each group is padded so
    /// that the inputs after it keep theirs.
    align: u64,
    /// By ascending position.
    groups: Vec<PadGroup>,
    /// Pad bytes of the groups before each, then the total.
    prefix: Vec<u64>,
}

impl PadSection {
    fn new(output: OutputSectionId, align: u64, groups: Vec<PadGroup>) -> Self {
        // Every input's alignment divides its output's: padding each group
        // to that keeps the input it precedes, and all after it, aligned.
        let align = align.max(1);
        let mut prefix = vec![0];
        for group in &groups {
            prefix.push(prefix.last().unwrap() + (group.targets.len() as u64 * PAD_SIZE).next_multiple_of(align));
        }
        Self { output, align, groups, prefix }
    }

    /// Pad bytes in groups at or before `offset` (`inclusive`), or strictly
    /// before it.
    pub fn shift(&self, offset: u64, inclusive: bool) -> u64 {
        let groups = self.groups.partition_point(|g| g.position < offset || (inclusive && g.position == offset));
        self.prefix[groups]
    }

    pub fn total(&self) -> u64 {
        *self.prefix.last().unwrap()
    }

    /// Each group, the pad bytes before it, and its own.
    pub fn groups(&self) -> impl ExactSizeIterator<Item = (&PadGroup, u64, u64)> + '_ {
        self.groups.iter().zip(self.prefix.windows(2)).map(|(group, pair)| (group, pair[0], pair[1] - pair[0]))
    }

    /// Pad bytes, erratum stubs included, between an island put right before
    /// `input` and that input.
    pub fn before_input(&self, (file, section): (usize, usize)) -> u64 {
        self.groups()
            .find_map(|(group, _, bytes)| {
                let anchor = group.anchor.filter(|anchor| anchor.input == (file, section, 0))?;
                Some(bytes + anchor.stubs)
            })
            .unwrap_or(0)
    }
}

/// The pads of every output section, ordered by output section.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pads {
    sections: Vec<PadSection>,
}

impl Pads {
    pub fn sections(&self) -> &[PadSection] {
        &self.sections
    }

    pub fn section(&self, output: OutputSectionId) -> Option<&PadSection> {
        let at = self.sections.binary_search_by_key(&output, |s| s.output).ok()?;
        Some(&self.sections[at])
    }

    /// [`PadSection::shift`] of `output`'s pads; zero without any.
    pub fn shift<const INCLUSIVE: bool>(&self, output: OutputSectionId, offset: u64) -> u64 {
        self.section(output).map_or(0, |section| section.shift(offset, INCLUSIVE))
    }

    pub fn count(&self) -> usize {
        let groups = self.sections.iter().flat_map(|s| &s.groups);
        groups.map(|group| group.targets.len()).sum()
    }

    /// Whether a script's body lays out some group.
    pub fn anchored(&self) -> bool {
        self.sections.iter().any(|section| section.groups.iter().any(|group| group.anchor.is_some()))
    }

    /// The pads whose (output section, target offset) `keep` accepts.
    pub fn retain(&self, keep: impl Fn(OutputSectionId, u64) -> bool) -> Self {
        let sections = self.sections.iter().filter_map(|section| {
            let groups: Vec<PadGroup> = (section.groups.iter())
                .map(|group| {
                    let kept = group.targets.iter().copied().filter(|target| keep(section.output, target.offset));
                    PadGroup { targets: kept.collect(), ..*group }
                })
                .filter(|group| !group.targets.is_empty())
                .collect();
            (!groups.is_empty()).then(|| PadSection::new(section.output, section.align, groups))
        });
        Self { sections: sections.collect() }
    }

    /// Pads for those of `targets` (addresses in the island-free `layout`)
    /// whose first instruction is not a landing pad. Targets outside every
    /// input section (PLT entries and other linker-made code, which carry
    /// their own pads) need none. `stubs` are the erratum stub groups, as
    /// (output section, start, end, whether the group precedes the input at
    /// its end instead of following the one at its start): a pad before an
    /// input goes before its stubs, and one after the last input past any
    /// there. `folded` says which inputs ICF folded into another.
    pub fn plan(
        par: &bald_par::Par,
        files: &[FileRef],
        layout: VeneerLayout<'_, '_>,
        mut targets: Vec<u64>,
        stubs: &[(OutputSectionId, u64, u64, bool)],
        folded: impl Fn(usize, usize) -> bool + Sync,
    ) -> Result<Self> {
        par.sort_unstable(&mut targets);
        targets.dedup();
        let code_flags = SHF_ALLOC | SHF_EXECINSTR;
        let mut code: Vec<(u64, u64, OutputSectionId)> = (layout.outsecs.iter().enumerate())
            .filter(|(_, s)| s.flags & code_flags == code_flags && !s.is_nobits() && s.size > 0)
            .map(|(i, s)| (s.addr, s.addr + s.size, OutputSectionId::from_usize_unchecked(i)))
            .collect();
        code.sort_unstable_by_key(|&(start, ..)| start);
        let located: Vec<(OutputSectionId, u64)> = (targets.iter())
            .filter_map(|&target| {
                let at = code.partition_point(|&(start, ..)| start <= target).checked_sub(1)?;
                let (start, end, output) = code[at];
                (target < end).then_some((output, target - start))
            })
            .collect();
        if located.is_empty() {
            return Ok(Self::default());
        }
        let mut wanted = vec![false; layout.outsecs.len()];
        for &(output, _) in &located {
            wanted[output.index()] = true;
        }
        // The nonempty input sections of those output sections, by offset.
        let (wanted, folded) = (&wanted, &folded);
        let mut inputs: Vec<(OutputSectionId, u64, u32, u32)> = (par.iter(layout.placements))
            .enumerate()
            .flat_map_iter(|(file, placements)| {
                placements.iter().enumerate().filter_map(move |(shndx, placement)| {
                    let output = placement.out_sec.output_section()?;
                    let size = files[file].section_geometry(shndx).0;
                    (wanted[output.index()] && size > 0 && !folded(file, shndx)).then_some((
                        output,
                        placement.offset,
                        file as u32,
                        shndx as u32,
                    ))
                })
            })
            .collect();
        par.sort_unstable(&mut inputs);
        let found = par
            .iter(&located)
            .map(|&(output, target)| -> Result<Option<Found>> {
                let after = inputs.partition_point(|&(o, offset, ..)| (o, offset) <= (output, target));
                let Some(&(o, start, file, shndx)) = after.checked_sub(1).map(|at| &inputs[at]) else {
                    return Ok(None);
                };
                if o != output {
                    return Ok(None);
                }
                let bytes = files[file as usize].section_bytes(shndx as usize)?;
                let at = (target - start) as usize;
                // Past its section's end the target is linker-made code.
                let Some(word) = bytes.get(at..).and_then(|tail| tail.first_chunk::<4>()) else {
                    return Ok(None);
                };
                if is_landing_pad(u32::from_le_bytes(*word)) {
                    return Ok(None);
                }
                // A target too far into its section for a pad before it to
                // reach takes one after the section, before the next input
                // (or at the end of the last).
                let own = (file as usize, shndx as usize);
                let next = inputs.get(after).filter(|&&(o, ..)| o == output);
                let (next, following) = next.map_or_else(
                    || {
                        let end = start + bytes.len() as u64;
                        let stubs = stubs.iter().find(|s| s.0 == output && s.1 == end && !s.3);
                        let end = stubs.map_or(end, |stubs| stubs.2);
                        (end, (own.0, own.1, end - start))
                    },
                    |&(_, offset, file, shndx)| (offset, (file as usize, shndx as usize, 0)),
                );
                let (position, input) = if target - start > PAD_REACH && next - target <= PAD_REACH {
                    (next, following)
                } else {
                    (start, (own.0, own.1, 0))
                };
                let lead = stubs.iter().find(|s| input.2 == 0 && s.0 == output && s.2 == position && s.3);
                let stubs = lead.map_or(0, |lead| lead.2 - lead.1);
                let anchor = layout.outsecs[output].script_index().map(|_| PadAnchor { input, stubs });
                let target = PadTarget { offset: target, input: (own.0, own.1, target - start) };
                Ok(Some((output, position - stubs, anchor, target)))
            })
            .collect::<Result<Vec<_>>>()?;
        let mut found: Vec<_> = found.into_iter().flatten().collect();
        found.sort_unstable_by_key(|&(output, position, _, target)| (output, position, target.offset));
        let mut sections: Vec<PadSection> = Vec::new();
        let mut groups: Vec<PadGroup> = Vec::new();
        for (at, &(output, position, anchor, target)) in found.iter().enumerate() {
            match groups.last_mut() {
                Some(group) if group.position == position => group.targets.push(target),
                _ => groups.push(PadGroup { position, anchor, targets: vec![target] }),
            }
            if found.get(at + 1).is_none_or(|&(next, ..)| next != output) {
                sections.push(PadSection::new(output, layout.outsecs[output].align, std::mem::take(&mut groups)));
            }
        }
        Ok(Self { sections })
    }
}

/// A pad's words: `bti c; b target; nop; nop`, the branch from `address + 4`.
pub fn pad_code(address: u64, target: u64) -> [u32; 4] {
    let delta = target.wrapping_sub(address).wrapping_sub(4) as i64 >> 2;
    let branch = bald_aarch64_encoding::patch_field(0x1400_0000, 0, 26, delta as u32);
    let nop = bald_aarch64_encoding::NOP;
    [bald_aarch64_encoding::BTI_C, branch, nop, nop]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn section(align: u64, groups: &[(u64, &[u64])]) -> PadSection {
        let group = |&(position, targets): &(u64, &[u64])| PadGroup {
            position,
            anchor: None,
            targets: targets.iter().map(|&offset| PadTarget { offset, input: (0, 1, offset - position) }).collect(),
        };
        PadSection::new(OutputSectionId::from_u32(3), align, groups.iter().map(group).collect())
    }

    /// Each group's position, the pad bytes before it, and its targets.
    fn all(section: &PadSection) -> Vec<(u64, u64, Vec<u64>)> {
        let offsets = |group: &PadGroup| group.targets.iter().map(|target| target.offset).collect();
        section.groups().map(|(group, before, _)| (group.position, before, offsets(group))).collect()
    }

    #[test]
    fn shifts_count_groups_at_or_before_an_offset() {
        let pads = section(16, &[(0x100, &[0x100, 0x140]), (0x400, &[0x480])]);
        assert_eq!(pads.shift(0xff, true), 0);
        assert_eq!(pads.shift(0x100, false), 0);
        assert_eq!(pads.shift(0x100, true), 32);
        assert_eq!(pads.shift(0x400, false), 32);
        assert_eq!(pads.shift(0x400, true), 48);
        assert_eq!(pads.total(), 48);
        assert_eq!(all(&pads), [(0x100, 0, vec![0x100, 0x140]), (0x400, 32, vec![0x480])]);
    }

    #[test]
    fn groups_are_padded_to_the_output_alignment() {
        let pads = section(0x1000, &[(0, &[0]), (0x2000, &[0x2000, 0x2010])]);
        assert_eq!(pads.shift(0x2000, false), 0x1000);
        assert_eq!(pads.total(), 0x2000);
        assert_eq!(all(&pads), [(0, 0, vec![0]), (0x2000, 0x1000, vec![0x2000, 0x2010])]);
    }

    #[test]
    fn retain_drops_unused_pads_and_empty_groups() {
        let pads = Pads { sections: vec![section(16, &[(0x100, &[0x100, 0x140]), (0x400, &[0x480])])] };
        let kept = pads.retain(|_, target| target == 0x140);
        assert_eq!(kept.count(), 1);
        assert_eq!(all(&kept.sections()[0]), [(0x100, 0, vec![0x140])]);
        assert_eq!(pads.retain(|_, _| false), Pads::default());
    }

    #[test]
    fn pad_code_branches_from_its_second_word() {
        assert_eq!(pad_code(0x1000, 0x1100), [0xd503_245f, 0x1400_003f, 0xd503_201f, 0xd503_201f]);
        // Backward: b #-0x104 from 0x1104.
        assert_eq!(pad_code(0x1100, 0x1000)[1], 0x17ff_ffbf);
        // Across the top of the address space the distance wraps, as in a
        // release build, instead of overflowing.
        assert_eq!(pad_code(u64::MAX - 3, 0)[1], 0x1400_0000);
        assert_eq!(pad_code(0, u64::MAX - 3)[1], 0x17ff_fffe);
    }
}
