use bald_args_diagnostics::Diagnostics;
use bald_eh_frame_policy::Policy;
use bald_eh_frame_runs::spans::{Span, Starts, place};
use bald_elf_arm::R_ARM_REL32;
use bald_elf_types::{
    EM_386, EM_AARCH64, EM_ARM, EM_X86_64, R_386_32, R_386_PC32, R_386_PLT32, R_AARCH64_ABS64, R_AARCH64_PREL32,
    R_AARCH64_PREL64, R_ARM_ABS32, R_X86_64_64, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32, STT_GNU_IFUNC,
};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_placement::Placement;
use bald_layout_script_types::EhFrames;
use bald_reloc_records::Relocations;
use bald_resolve_types::Resolution;

fn direct(machine: u16, relocation: u32, encoding: u8, converted: bool) -> usize {
    match (machine, relocation, encoding) {
        (EM_X86_64, R_X86_64_PC32 | R_X86_64_PLT32, 0x1b) | (EM_AARCH64, R_AARCH64_PREL32, 0x1b) => 4,
        (EM_X86_64, R_X86_64_PC64, 0x1c) | (EM_AARCH64, R_AARCH64_PREL64, 0x1c) => 8,
        (EM_386, R_386_PC32 | R_386_PLT32, 0x10 | 0x13 | 0x18 | 0x1b)
        | (EM_ARM, R_ARM_REL32, 0x10 | 0x13 | 0x18 | 0x1b) => 4,
        (EM_X86_64, R_X86_64_64, 0) | (EM_AARCH64, R_AARCH64_ABS64, 0) => 8,
        (EM_386, R_386_32, 0) | (EM_ARM, R_ARM_ABS32, 0) => 4,
        (EM_X86_64, R_X86_64_64, 0x1c) | (EM_AARCH64, R_AARCH64_ABS64, 0x1c) if converted => 8,
        (EM_386, R_386_32, 0x1b) | (EM_ARM, R_ARM_ABS32, 0x1b) if converted => 4,
        _ => 0,
    }
}
#[derive(Clone, Copy)]
struct Coordinate {
    output: usize,
    value: u64,
    base: u64,
    size: u64,
    width: usize,
    exact: bool,
}
#[derive(Clone, Copy)]
enum Target {
    Omit,
    Unknown,
    Known(Coordinate),
}

/// Shared inputs for the existing record parser's header observations.
pub struct Context<'a, 'link> {
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    placements: &'a [&'link mut [Placement]],
    section: InputSectionId,
    data: &'link [u8],
    policy: Policy,
    unsorted: bool,
    big_endian: bool,
}
impl<'a, 'link> Context<'a, 'link> {
    pub fn new(
        files: &'a [FileRef<'link>],
        resolution: &'a Resolution<'link>,
        placements: &'a [&'link mut [Placement]],
        section: InputSectionId,
        data: &'link [u8],
        policy: Policy,
        unsorted: bool,
    ) -> Self {
        let big_endian = files[section.file().index()].big_endian;
        Self { files, resolution, placements, section, data, policy, unsorted, big_endian }
    }
}

fn classify(context: &Context<'_, '_>, relocation: bald_elf_abi::Rela, pc_enc: u8, converted: bool) -> Target {
    let Context { files, resolution, placements, section: input_section, policy, .. } = context;
    let object = files[input_section.file().index()];
    let symbol = relocation.sym() as usize;
    // Applying the record reports a symbol past the table; plan nothing.
    let Some(input) = object.symbols.get(symbol) else {
        return Target::Unknown;
    };
    if !policy.lld
        && (input.is_undef()
            || symbol >= object.first_global
                && object.sym_real_section(symbol).is_some_and(|own| {
                    placements[input_section.file().index()][own.index()].out_sec == bald_layout_placement::DROPPED
                }))
    {
        return Target::Omit;
    }
    let target = if symbol < object.first_global {
        object
            .sym_real_section(symbol)
            .map(|section| (InputSectionId::new(input_section.file(), section), input.st_value))
    } else {
        bald_eh_frame_policy::section_target(files, resolution, input_section.file(), relocation.sym())
    };
    let Some((section, value)) = target else {
        return if policy.lld { Target::Unknown } else { Target::Omit };
    };
    let placement = placements[section.file().index()][section.section().index()];
    let Some(output) = placement.out_sec.output_section() else {
        return Target::Unknown;
    };
    let source = &files[section.file().index()].sections[section.section().index()];
    let width = direct(object.e_machine, relocation.rtype(), pc_enc, converted);
    Target::Known(Coordinate {
        output: output.index(),
        value,
        base: placement.offset,
        size: source.sh_size,
        width,
        exact: symbol >= object.first_global
            || input.sym_type() == STT_GNU_IFUNC
            || width == 0
            || source.sh_flags & (bald_elf_types::SHF_TLS | bald_elf_types::SHF_LINK_ORDER) != 0,
    })
}

#[derive(Default, PartialEq, Eq)]
enum Decision {
    #[default]
    Proven,
    NeedsReplay,
    Omit,
}
/// Per-input proof state: no metadata is retained for individual FDEs.
#[derive(Default)]
pub struct Tracker {
    key: Option<(u64, u8, bool)>,
    builder: bald_eh_frame_policy::HeaderPlanBuilder,
    /// The FDEs being counted against one known target. A run ends when the
    /// key changes, when an FDE has no relocation, or as soon as it proves
    /// uncertain, since nothing more is counted after that.
    run: Option<Run>,
    decision: Decision,
}
/// Consecutive FDEs whose `pc_begin` names the same known target.
struct Run {
    coordinate: Coordinate,
    starts: Starts,
    unordered: bool,
    exact: bool,
}

impl Run {
    /// Count an FDE of the same target. The answer is whether the run ends because it can't be sure of the rest.
    #[inline(always)]
    fn follow(
        &mut self,
        context: &Context<'_, '_>,
        at: u64,
        relocation: bald_elf_abi::Rela,
        table: &Relocations<'_>,
        rows: std::ops::Range<usize>,
        extent: Option<u64>,
    ) -> bool {
        if !self.starts.follow(relocation.r_addend) {
            self.unordered = true;
            return true;
        }
        let width = self.coordinate.width;
        let range = at + width as u64;
        let extent = if context.policy.lld {
            match width {
                4 => bald_binary_read::read_u32_le(context.data, range as usize)
                    .map(|v| u64::from(if context.big_endian { v.swap_bytes() } else { v })),
                8 => bald_binary_read::read_u64_le(context.data, range as usize)
                    .map(|v| if context.big_endian { v.swap_bytes() } else { v }),
                _ => None,
            }
        } else {
            extent
        };
        self.exact = !self.starts.extent(extent)
            || (rows.start + 1 < rows.end && crowded(table, rows, at, range + width as u64, relocation.r_offset));
        self.exact
    }
}

/// Whether relocations of `rows` other than the one at `own` apply to the addresses from `at` to `end`, or two apply at
/// `at`. Most FDEs have one relocation, so this stays out of the loop over them.
#[inline(never)]
fn crowded(table: &Relocations<'_>, rows: std::ops::Range<usize>, at: u64, end: u64, own: u64) -> bool {
    let mut here = 0;
    for row in table.slice(rows).iter() {
        here += usize::from(row.r_offset == at);
        if here > 1 || row.r_offset >= at && row.r_offset < end && row.r_offset != own {
            return true;
        }
    }
    false
}

impl Tracker {
    #[inline]
    #[expect(clippy::too_many_arguments)]
    pub fn observe(
        &mut self,
        context: &Context<'_, '_>,
        at: u64,
        pc_enc: u8,
        converted: bool,
        relocation: Option<bald_elf_abi::Rela>,
        table: &Relocations<'_>,
        rows: std::ops::Range<usize>,
        extent: Option<u64>,
    ) {
        if self.decision == Decision::Omit || (self.decision == Decision::NeedsReplay && context.policy.lld) {
            return;
        }
        let Some(relocation) = relocation else {
            self.flush();
            if context.policy.lld {
                self.decision = Decision::NeedsReplay;
                self.builder.push_unknown();
            } else {
                self.decision = Decision::Omit;
                self.builder.push_omit();
            }
            return;
        };
        let key = (relocation.r_info, pc_enc, converted);
        if self.key != Some(key) && !self.enter(context, key, relocation) {
            return;
        }
        let Some(run) = &mut self.run else {
            return;
        };
        if run.follow(context, at, relocation, table, rows, extent) {
            self.flush();
        }
    }

    /// Start the run of a new target. Without one, nothing more is known about this FDE.
    #[inline(always)]
    fn enter(&mut self, context: &Context<'_, '_>, key: (u64, u8, bool), relocation: bald_elf_abi::Rela) -> bool {
        self.flush();
        self.key = Some(key);
        match classify(context, relocation, key.1, key.2) {
            Target::Omit => {
                self.decision = Decision::Omit;
                self.builder.push_omit();
                return false;
            }
            Target::Unknown => {
                self.decision = Decision::NeedsReplay;
                self.builder.push_unknown();
                return false;
            }
            Target::Known(coordinate) => {
                if coordinate.exact || context.unsorted {
                    self.decision = Decision::NeedsReplay;
                    self.builder.push_unknown();
                    return false;
                }
                if self.decision == Decision::Proven {
                    self.run = Some(Run {
                        coordinate,
                        starts: Starts::new(relocation.r_addend, !context.policy.lld),
                        unordered: false,
                        exact: false,
                    });
                }
            }
        }
        true
    }

    /// End the current run, if any, recording its span.
    fn flush(&mut self) {
        let Some(run) = self.run.take() else {
            return;
        };
        let Coordinate { output, value, base, size, .. } = run.coordinate;
        let starts = run.starts;
        // The run is increasing, so all of it lies in the input section if
        // both ends do. The writer replays anything else.
        let (low, high) = (place(base, value, size, starts.first), place(base, value, size, starts.high()));
        let exact = run.exact || run.unordered || low.is_none() || high.is_none();
        if exact && self.decision == Decision::Proven {
            self.decision = Decision::NeedsReplay;
        }
        self.builder.push_span(
            starts.count,
            Span { section: output, low: low.unwrap_or(0), high: high.unwrap_or(u64::MAX) },
            exact,
            run.unordered,
        );
    }
    pub fn finish(mut self) -> bald_eh_frame_policy::HeaderPlanBuilder {
        self.flush();
        self.builder
    }
}

/// Finalize conservative facts. Ambiguous rows are counted by the actual
/// writer during layout settlement; the collector already has the raw count.
pub fn plan(diagnostics: &Diagnostics, eh: &mut EhFrames, builder: bald_eh_frame_policy::HeaderPlanBuilder) {
    let plan = builder.finish();
    eh.table = plan.table;
    if plan.table == bald_eh_frame_policy::Table::Omit {
        eh.fde_count = 0;
    }
    eh.header_proof =
        Some(Box::new(bald_eh_frame_policy::HeaderProof { rewrites: None, spans: plan.spans, exact: plan.exact }));
    if eh.table == bald_eh_frame_policy::Table::Omit {
        diagnostics.warn(format_args!("error in .eh_frame; no .eh_frame_hdr table will be created"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether an FDE whose code address and length are at 8 and 12 is crowded by relocations at `offsets`.
    fn crowds(offsets: &[u64]) -> bool {
        let rows: Vec<_> =
            offsets.iter().map(|&r_offset| bald_elf_abi::Rela { r_offset, r_info: 0, r_addend: 0 }).collect();
        crowded(&Relocations::Full(&rows), 0..rows.len(), 8, 16, 8)
    }

    #[test]
    fn only_other_relocations_of_the_range_crowd_it() {
        assert!(!crowds(&[8]));
        assert!(!crowds(&[8, 16, 20]));
        assert!(crowds(&[8, 12]));
        assert!(crowds(&[8, 8]));
        assert!(crowds(&[10, 8]));
    }

    #[test]
    fn rows_of_other_records_do_not_count() {
        let row = |r_offset| bald_elf_abi::Rela { r_offset, r_info: 0, r_addend: 0 };
        assert!(!crowded(&Relocations::Full(&[row(12), row(8), row(12)]), 1..2, 8, 16, 8));
    }
}
