#![forbid(unsafe_code)]
pub mod dropped;
pub mod headers;
pub mod names;
pub mod pass;
use bald_script_symbol_types::snapshots::SectionSnapshot;
use rustc_hash::FxHashMap;
#[derive(Default)]
pub struct EmptySections {
    pub next_section: Option<usize>,
    pub memory_cursor: Option<u64>,
    /// GNU's `*default*` region cursor: `.` at the last top-level assignment.
    pub default_region_dot: u64,
    /// GNU: where the last allocated section left `.`, while non-allocated
    /// ones placed since moved it; the default region resumes there.
    pub alloc_end: Option<u64>,
    pub made: &'static [(&'static [u8], u64)],
    pub listed: FxHashMap<Vec<u8>, (u64, u64)>,
    pub load_addresses: FxHashMap<Vec<u8>, u64>,
    pub alignments: FxHashMap<Vec<u8>, u64>,
}
impl EmptySections {
    /// A top-level statement: the default region resumes at `.`.
    pub fn reset(&mut self, dot: u64) {
        (self.default_region_dot, self.alloc_end) = (dot, None);
    }
    /// GNU: a section placed from `before`. Only one that moves BFD's
    /// default region (`allocated`) lets it follow `.`.
    pub fn placed(&mut self, gnu: bool, allocated: bool, before: u64) {
        if gnu {
            self.alloc_end = if allocated { None } else { Some(self.alloc_end.unwrap_or(before)) };
        }
    }
    /// Where BFD's default region resumes for an allocated `output` with
    /// no address, if non-allocated sections moved `.` off it.
    pub fn resumes(&self, gnu: bool, output: &bald_layout_merge_types::OutputSection) -> Option<u64> {
        self.alloc_end.filter(|_| gnu && output.flags & bald_elf_types::SHF_ALLOC != 0)
    }
    /// Record the evaluated address and frontend-specific ALIGNOF value.
    pub fn remember(&mut self, name: &[u8], (address, alignment): (u64, u64), query_alignment: bool) {
        self.alignments.insert(name.to_vec(), if query_alignment { alignment } else { 0 });
        self.listed.insert(name.to_vec(), (address, alignment));
    }

    pub fn new(made: &'static [(&'static [u8], u64)]) -> Self {
        Self { made, ..Self::default() }
    }
    pub fn made(arch: bald_elf_types::Arch) -> &'static [(&'static [u8], u64)] {
        bald_script_symbol_types::snapshots::made_sections(arch)
    }
    pub fn made_align(&self, name: &[u8]) -> Option<u64> {
        let made = self.made.iter().find(|(made, _)| *made == name);
        made.map(|&(_, align)| align)
    }
}

/// Each script output's place after a pass, for the next one to read.
pub fn snapshots(outputs: &[bald_layout_merge_types::OutputSection]) -> FxHashMap<Vec<u8>, SectionSnapshot> {
    outputs
        .iter()
        .filter(|o| o.script_name_primary)
        .map(|o| (o.name.to_vec(), SectionSnapshot::new(o.addr, o.lma.get(), o.size)))
        .collect()
}

/// BFD allocates a section the first time a pass gives it bytes, and it then
/// stays in the region that chose. Without this a body such as `. = ALIGN(16)`
/// could hold padding in one region and none in the other, for ever.
pub fn keep_allocated(
    sections: &mut FxHashMap<Vec<u8>, SectionSnapshot>,
    before: &FxHashMap<Vec<u8>, SectionSnapshot>,
) {
    for (name, section) in sections.iter_mut().filter(|(_, section)| !section.allocated) {
        section.allocated = before.get(name).is_some_and(|before| before.allocated);
    }
}

/// Removed GNU descriptions without an address never change the live counter.
pub fn absent_dot(
    lld: bool,
    assignments: bool,
    addressed: bool,
    before: u64,
    (body, raw): (u64, u64),
    ignored: Option<u64>,
) -> (u64, Option<u64>) {
    // GNU ld moves `.` to a removed symbol-free section's address, unaligned.
    let dot = if (lld && !assignments) || (!lld && !addressed) {
        before
    } else if !lld && !assignments {
        raw
    } else {
        body
    };
    // Named assignments instantiate the new body's counter. A removed body
    // containing only selectors or empty dot markers keeps the prior live dot.
    let ignored = if assignments {
        None
    } else if lld || addressed {
        ignored.or(Some(before))
    } else {
        ignored
    };
    (dot, ignored)
}

/// Whether the output section after a removed empty one starts where the
/// removed one began. A following assignment sees the moved dot, but GNU
/// starts the next section at the old one after an address, or after an
/// `ALIGN` it applied for the removed section's assignments.
pub fn resumes_next(lld: bool, assignments: bool, output: &bald_script_sections::OutputSection) -> bool {
    output.addr.is_some() || !lld && assignments && output.align.is_some()
}

/// A removed GNU body that assigns symbols leaves `.` where its ALIGN or
/// region put it, as an absent one does; any other resumes the prior dot.
pub fn removed_dot(
    lld: bool,
    output: Option<&bald_script_sections::OutputSection>,
    used: impl Fn(&bald_script_expr::Assign) -> bool,
    (before, address): (u64, u64),
) -> u64 {
    let named = |o: &bald_script_sections::OutputSection| {
        o.body.iter().filter_map(bald_script_sections::SecCommand::assign).any(|a| !a.is_dot() && used(a))
    };
    if !lld && output.is_some_and(|o| (o.align.is_some() || o.region.is_some()) && named(o)) { address } else { before }
}

/// LLD ignores the `>region` of a section that takes no memory, and says so.
/// It drops an empty one first.
pub fn warn_unallocated(
    script: &bald_script_sections::Sections,
    section: &bald_layout_merge_types::OutputSection,
    output: Option<&bald_script_sections::OutputSection>,
    declared: bool,
) {
    if script.lld
        && declared
        && section.size != 0
        && section.flags & bald_elf_types::SHF_ALLOC == 0
        && output.is_some_and(|output| output.region.is_some())
    {
        script.lazy_warnings.push_once_parts(
            "ignoring memory region assignment for non-allocatable section '",
            &section.name,
            "'",
        );
    }
}
