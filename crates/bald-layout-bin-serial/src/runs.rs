//! Store the runs of sections that the parallel binner packed file by file.
use crate::{Misfit, append};
use bald_arithmetic::Pow2Alignment;
use bald_elf_types::{SHF_MERGE, SHF_TLS};
use bald_layout_bin_chunks::{FileMergeId, PackedClass, SecClass};
use bald_layout_bin_hinted::HintedSections;
use bald_layout_merge_types::{MergeMapId, OutputSection, OutputSectionId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, Placement};
use bald_layout_script_types::OutSecs;
use bald_layout_section_init::{default_statement, same_class};
use bald_section_hints::HintedName;

const SEC_CACHE_BITS: u32 = 6;
const SEC_CACHE_SLOTS: usize = 1 << SEC_CACHE_BITS;

#[inline]
fn cache_slot(address: usize) -> usize {
    const MULTIPLIER: usize = (0x9E37_79B9_7F4A_7C15u64 >> (u64::BITS - usize::BITS)) as usize;
    address.wrapping_mul(MULTIPLIER) >> (usize::BITS - SEC_CACHE_BITS)
}

/// Where a name is. Two names there with one length are the same.
#[inline(always)]
fn spot(name: &[u8]) -> (usize, usize) {
    (name.as_ptr() as usize, name.len())
}

/// The section that a name got last, and the flags and type that it had.
#[derive(Clone, Copy)]
pub struct Last {
    pub id: OutputSectionId,
    pub flags: u64,
    pub sh_type: u32,
}

/// What each recent name got last.
pub struct Recent([(usize, usize, Last); SEC_CACHE_SLOTS]);

impl Recent {
    pub fn new() -> Self {
        Self([(0, 0, Last { id: OutputSectionId::from_u32(0), flags: 0, sh_type: 0 }); SEC_CACHE_SLOTS])
    }

    #[inline(always)]
    pub fn get(&self, name: &[u8]) -> Option<Last> {
        let (address, len) = spot(name);
        let last = self.0[cache_slot(address)];
        if last.0 == address && last.1 == len { Some(last.2) } else { None }
    }

    #[inline(always)]
    pub fn set(&mut self, name: &[u8], last: Last) {
        let (address, len) = spot(name);
        self.0[cache_slot(address)] = (address, len, last);
    }
}

impl Default for Recent {
    fn default() -> Self {
        Self::new()
    }
}

/// The output section of a run in GNU mode without a linker script.
#[inline]
pub fn gnu_section(
    recent: &mut Recent,
    outsecs: &mut OutSecs,
    name: &[u8],
    flags: u64,
    sh_type: u32,
) -> OutputSectionId {
    if let Some(last) = recent.get(name) {
        let section = &outsecs.secs[last.id.index()];
        if same_class(section.flags, section.sh_type, flags, sh_type, false) || default_statement(name) {
            return last.id;
        }
    }
    let id = outsecs.get_default_sec(name, flags, sh_type);
    recent.set(name, Last { id, flags, sh_type });
    id
}

/// The output section of a run in LLD mode without a linker script.
#[inline]
pub fn lld_section(
    (hinted, recent): (&mut HintedSections, &mut Recent),
    outsecs: &mut OutSecs,
    name: &[u8],
    flags: u64,
    sh_type: u32,
) -> OutputSectionId {
    if let Some(name) = HintedName::from_output(name) {
        return hinted.section(outsecs, name, flags, sh_type);
    }
    if let Some(last) = recent.get(name)
        && outsecs.secs[last.id.index()].sh_type == sh_type
    {
        return last.id;
    }
    let id = outsecs.get_sec_for(name, flags, sh_type, true);
    recent.set(name, Last { id, flags, sh_type });
    id
}

/// What an output section takes from a run.
#[derive(Clone, Copy)]
pub struct Run {
    /// The flags of the run's first section.
    pub first_flags: u64,
    /// The flags that the output takes from any of its sections.
    pub flags: u64,
    pub sh_type: u32,
    pub align: Pow2Alignment,
    pub size: u64,
}

/// Store a run at the end of its output section and return its offset.
#[inline(always)]
pub fn store_run(output: &mut OutputSection, run: Run) -> Result<u64, Misfit> {
    if (output.flags ^ run.first_flags) & SHF_TLS != 0 && output.inputs.any() {
        return Err(Misfit::Threads);
    }
    output.inputs.add_ordinary();
    output.flags |= run.flags & !SHF_MERGE;
    append(output, run.sh_type, run.align, run.size).map_err(Misfit::Size)
}

/// The place of a section that lies `rel` bytes past the start of its run.
/// `starts` has the section and the offset that each run of the file got.
#[inline(always)]
pub fn placed(starts: &[(OutputSectionId, u64)], run: usize, rel: u64) -> Placement {
    let (section, start) = starts[run];
    Placement { out_sec: section.into(), offset: start + rel }
}

/// A placement in the 12 bytes of a class.
#[inline(always)]
fn packed(placement: Placement) -> PackedClass {
    bytemuck::cast(placement)
}

/// Replace the class of a section by its placement. `starts` has the place of each run of its file.
#[inline(always)]
pub fn place_class(
    slot: &mut PackedClass,
    starts: &[(OutputSectionId, u64)],
    merge: impl Fn(FileMergeId) -> MergeMapId,
) {
    *slot = packed(match slot.get() {
        SecClass::Dropped | SecClass::Property | SecClass::RiscvAttrs => Placement { out_sec: DROPPED, offset: 0 },
        SecClass::Merge(id) => Placement::merge(merge(id)),
        SecClass::EhFrame => Placement { out_sec: EH_FRAME_SEC, offset: 0 },
        SecClass::Normal { chunk, rel } => placed(starts, chunk.index(), rel),
    });
}

#[test]
fn common_outputs_cannot_evict_each_other_at_any_load_address() {
    let names: &[&[u8]] =
        &[b".text", b".rodata", b".data", b".bss", b".tdata", b".tbss", b".data.rel.ro", b".gcc_except_table"];
    for (i, &name) in names.iter().enumerate() {
        let output = bald_layout_bin_names::output_name(name);
        assert_eq!(output, name);
        for &other in &names[..i] {
            let previous = bald_layout_bin_names::output_name(other);
            // Multiplication wraps, so the hash of the distance is the
            // difference of the hashes. Dropping low bits can add one
            // slot of carry. Neither result may be zero modulo the table.
            let distance = output.as_ptr().addr().wrapping_sub(previous.as_ptr().addr());
            let delta = cache_slot(distance);
            assert!((1..SEC_CACHE_SLOTS - 1).contains(&delta), "{name:?} and {other:?}");
        }
    }
}
