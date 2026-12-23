//! Convergence snapshots and immutable backend-section measurements.
use bald_address_domains::Lma;
use bald_layout_merge_types::{OutputSection, OutputSectionId};

/// One output section's addresses from the previous convergence pass.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SectionSnapshot {
    pub address: u64,
    pub load_address: u64,
    pub size: u64,
    /// This or an earlier pass gave the section bytes.
    pub allocated: bool,
}
impl SectionSnapshot {
    pub const fn new(address: u64, load_address: u64, size: u64) -> Self {
        Self { address, load_address, size, allocated: size != 0 }
    }
}
const _: [(); 32] = [(); std::mem::size_of::<SectionSnapshot>()];

/// The always-made sections of `arch` (GNU ld 2.42's x86 backends).
#[expect(clippy::wildcard_enum_match_arm)]
pub fn made_sections(arch: bald_elf_types::Arch) -> &'static [(&'static [u8], u64)] {
    match arch {
        bald_elf_types::Arch::X86_64 | bald_elf_types::Arch::X32 => {
            &[(b".got", 8), (b".got.plt", 8), (b".igot.plt", 8), (b".iplt", 1), (b".rela.dyn", 8)]
        }
        bald_elf_types::Arch::X86 => {
            &[(b".got", 4), (b".got.plt", 4), (b".igot.plt", 4), (b".iplt", 1), (b".rel.dyn", 4)]
        }
        _ => &[],
    }
}

/// A `MEMORY` region while the walk is spending it.
pub struct Region {
    pub name: bald_script_name::Name,
    pub origin: u64,
    pub length: u64,
    /// Next free address; overflow is a placement error.
    pub cursor: u64,
}

/// A run-time region and the load region `AT>` names, by index.
pub type RegionPair = (Option<usize>, usize);

/// The load region a section without a load address of its own is put in.
#[derive(Clone, Copy)]
pub struct LoadRegion {
    pub pair: RegionPair,
    /// The address the load region is filled to.
    pub filled: u64,
}

impl LoadRegion {
    /// Nothing unless `applies` and the section runs in another region.
    pub fn of(applies: bool, vma: Option<usize>, lma: Option<usize>, regions: &[Region]) -> Option<Self> {
        let index = lma.filter(|_| applies && lma != vma)?;
        Some(Self { pair: (vma, index), filled: regions[index].cursor })
    }
}

/// section_for_dot uses the previous allocated section, or the next after a
/// dot assignment prepares its address; symbols past _end are excluded.
#[derive(Default)]
pub struct Overlay {
    pub explicit_lma: bool,
    /// An orphan interrupted consecutive members without ending their group.
    pub interrupted: bool,
    pub group: Option<u32>,
    pub vma: u64,
    pub lma: u64,
    pub end: u64,
    /// GNU's assignment after the last member has moved `.` to `end`.
    pub closed: bool,
}
impl Overlay {
    pub fn continuation_lma(&self, address: u64, gnu_relocatable: bool) -> u64 {
        if gnu_relocatable { address } else { self.lma }
    }
}

/// A script's proposed load address paired with the address where it runs.
/// A program header may override the output LMA without changing this history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoadAnchor {
    pub vma: u64,
    pub lma: Lma,
}

impl LoadAnchor {
    /// Preserve the LMA-to-VMA delta even when either address wraps.
    #[inline]
    pub const fn inherit(self, address: u64) -> Lma {
        self.lma.wrapping_add(address.wrapping_sub(self.vma))
    }
}

const _: [(); 16] = [(); std::mem::size_of::<LoadAnchor>()];

/// What GNU ld consults to give a section without `AT` a load address.
#[derive(Default)]
pub struct LoadTracking {
    /// Per run-time region (slot 0 for none): the address and load address
    /// of the last section placed there without a load region.
    pub last: Vec<Option<LoadAnchor>>,
    /// End of the last section without a load region, for overlay chaining.
    pub last_end: Vec<Option<u64>>,
    pub assigned: Vec<Option<usize>>,
    /// TLS NOBITS extent independent of the image location counter.
    pub tls_bss_end: u64,
    /// Last loaded output's u32 ID and whether its LMA resets, tracked for
    /// LLD's INSERT and for paged dynamic LLD scripts (see `tracking`).
    pub recent: Vec<Option<(u32, bool)>>,
    track_loads: bool,
    /// The previous output section's run-time and load regions.
    pub previous: Option<(Option<usize>, Option<usize>)>,
    /// Permissions of the preceding allocated output with contents or inputs. LLD starts a
    /// new implicit LOAD at permission changes, including within one AT> region.
    pub previous_permissions: Option<bald_layout_merge_types::LoadPermissions>,
}

impl LoadTracking {
    pub fn record(&mut self, section: OutputSectionId, region: Option<usize>, output: &OutputSection) {
        // LLD keeps an output with only empty inputs, and it starts a LOAD.
        if (output.size != 0 || output.inputs.any()) && output.flags & bald_elf_types::SHF_ALLOC != 0 {
            self.previous_permissions = Some(output.perm());
        }
        if self.last.len() != 1 {
            self.assigned.resize(self.assigned.len().max(section.index() + 1), None);
            self.assigned[section.index()] = region;
        }
        if self.track_loads
            && output.size != 0
            && output.flags & bald_elf_types::SHF_ALLOC != 0
            && !(output.is_nobits() && output.flags & bald_elf_types::SHF_TLS != 0)
        {
            self.recent.resize(self.last.len(), None);
            self.recent[region.map_or(0, |index| index + 1)] =
                Some((section.get(), self.previous.is_some_and(|(_, load)| load.is_some())));
        }
    }
    /// Whether `recent` follows the loaded outputs.
    pub fn tracking(&self) -> bool {
        self.track_loads
    }
    pub fn new(regions: usize, track_loads: bool) -> Self {
        Self {
            last: vec![None; regions + 1],
            last_end: vec![None; regions + 1],
            previous: None,
            previous_permissions: None,
            assigned: Vec::new(),
            tls_bss_end: 0,
            recent: Vec::new(),
            track_loads,
        }
    }
}
