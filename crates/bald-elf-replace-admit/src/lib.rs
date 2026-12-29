//! Which links the re-placing patch takes on, by their options alone.
//!
//! A full `--incremental` link asks this too. Where the re-placing patch
//! is to be had it lays code out as a plain link does; elsewhere each
//! `.text` section gets a slot to grow in, which is all the in-place patch
//! can do for an edit that changes a function's size.

pub mod interior;
mod reach;
pub mod warnings;

use bald_args_elf::{Bsymbolic, LinkArgs, OutputKind};
use bald_elf_types::{Arch, SHT_X86_64_UNWIND};
use bald_input_types::FileRef;
use bald_layout_control::Incremental;
use rayon::iter::ParallelIterator;

/// The names the link itself refers to: the entry, the initializers and
/// finalizers, `-u` names and `--defsym` aliases' targets.
pub fn required(args: &LinkArgs<'_, '_>) -> rustc_hash::FxHashSet<Vec<u8>> {
    let elf = args.elf;
    let mut required = rustc_hash::FxHashSet::default();
    required.insert(args.common.entry.as_bytes().to_vec());
    let names = args.common.init.iter().chain(elf.linking.fini.iter());
    required.extend(names.map(|name| name.as_bytes().to_vec()));
    required.extend(elf.dynamic.undefined.iter().map(|name| name.as_bytes().to_vec()));
    required.extend(elf.dynamic.defsym_aliases.iter().map(|(_, name)| name.as_bytes().to_vec()));
    required
}

/// Why no link with these options is re-placed, if none is.
pub fn refusal(args: &LinkArgs<'_, '_>) -> Option<&'static str> {
    let elf = args.elf;
    // A shared library whose own references bind through the loader, as
    // they do by default: `-Bsymbolic` and a dynamic list bind some of
    // them directly, which the image does not show.
    let kind = elf.output_kind;
    let shared = kind == OutputKind::Shared;
    if shared && (elf.dynamic.bsymbolic != Bsymbolic::Off || elf.dynamic.dynamic_list.is_some()) {
        return Some("a shared library that binds symbolically is not re-placed");
    }
    if !matches!(kind, OutputKind::Executable | OutputKind::Pie | OutputKind::Shared)
        || elf.script.script_sections.is_some()
        || !elf.dynamic.wrap.is_empty()
        || elf.optimization.emit_relocs
        || elf.layout.content.zero_to_bss
        || args.common.map_file.is_some()
    {
        return Some("its output kind, script or map is not re-placed");
    }
    // A patch moves no multiply-accumulate out of line.
    if elf.optimization.fix_cortex_a53_835769 {
        return Some("the Cortex-A53 erratum 835769 fix is not re-placed");
    }
    if elf.linking.retain_symbols.is_some() {
        return Some("re-placement requires an unfiltered global symbol table");
    }
    // The numbers count over all the objects' locals.
    if elf.linking.z_flags.unique_locals {
        return Some("-z unique-symbol is not re-placed");
    }
    // A patch lists no assembler label (`.L`) of an edited object.
    if args.common.temporaries == bald_args_common::Temporaries::All && !args.common.strip_all {
        return Some("--discard-none is not re-placed");
    }
    // A glob keeps every archive member's definition it matches, new ones
    // included. The patch knows the kept names one by one.
    if elf.layout.gc_sections && !elf.dynamic.undefined_glob.is_empty() {
        return Some("--undefined-glob with --gc-sections is not re-placed");
    }
    // It keeps every global definition, in an executable that exports none too.
    if elf.layout.gc_sections && elf.linking.gc_keep_exported && !shared {
        return Some("--gc-keep-exported in an executable is not re-placed");
    }
    // LLD warns of a listed symbol whose section the collection drops, which
    // any reference that goes can bring about.
    if elf.layout.gc_sections
        && elf.linking.ld_lld
        && elf.layout.warn_symbol_ordering
        && !(elf.layout.symbol_order.is_empty() && elf.optimization.call_graph_order.is_empty())
    {
        return Some("a warning of discarded symbols in an ordering file is not re-placed");
    }
    // The report reads every placed code section's flags, new ones included.
    if elf.linking.z_flags.cet.execute_only_report != bald_args_elf::CetReport::None {
        return Some("-z execute-only-report is not re-placed");
    }
    None
}

/// Whether an `--incremental` link of `files` for `arch` gives each
/// `.text` section a slot: where its edits cannot be re-placed. A patch
/// re-places only in an image with unwind tables, which no input without
/// an `.eh_frame` makes. Slots double the code of a debug build, and edits
/// to one were never seen to patch. Nor does a link whose
/// short-reach references the slots could part from their targets, or with
/// code that runs on into the next section.
pub fn slots(par: &bald_par::Par, args: &LinkArgs<'_, '_>, arch: Arch, files: &[FileRef<'_>]) -> bool {
    incremental(par, args, arch, files).uses_slots()
}

pub fn incremental(par: &bald_par::Par, args: &LinkArgs<'_, '_>, arch: Arch, files: &[FileRef<'_>]) -> Incremental {
    let elf = args.elf;
    // Archive-only device links have no direct object for the debug probe.
    if !elf.linking.incremental
        || arch == Arch::Amdgpu && !elf.linking.incremental_requested
        || elf.output_kind.is_relocatable()
        || elf.optimization.oformat.is_some()
    {
        return Incremental::Off;
    }
    let unwinds = |file: &FileRef<'_>| {
        file.sections.iter().any(|section| {
            section.sh_type == SHT_X86_64_UNWIND && arch == Arch::X86_64 || file.section_name(section) == b".eh_frame"
        })
    };
    if refusal(args).is_some()
        || !matches!(arch, Arch::X86_64 | Arch::Aarch64 | Arch::Riscv64)
        || !elf.layout.eh_frame_hdr
        || !files.iter().any(unwinds)
    {
        // The data of 32-bit and big-endian objects is their ELF64 image, whose
        // code is as it was: little-endian on AArch64 and RISC-V in any object.
        let runs_on = || {
            (arch.is_aarch64() || arch.is_x86_64() || arch.is_riscv())
                && par.iter(files).any(|file| bald_elf64_view::runs_on::any(file.data))
        };
        if reach::short_of_slots(par, arch, files) || runs_on() { Incremental::Replace } else { Incremental::Slots }
    } else {
        Incremental::Replace
    }
}

/// Eligible options for ordinary section GC. The population also validates
/// that every command input is an eagerly loaded file with a distinct key.
pub fn ordinary_gc(args: &LinkArgs<'_, '_>) -> bool {
    let elf = args.elf;
    elf.layout.gc_sections
        && elf.output_kind == OutputKind::Executable
        && !elf.linking.gc_keep_exported
        && !elf.linking.export_dynamic
        && args.common.icf == bald_args_common::IcfArg::None
        && elf.dynamic.version_script.is_none()
        && elf.dynamic.defsyms.is_empty()
        && elf.dynamic.defsym_aliases.is_empty()
        && !elf.script.replaces_default_script
        && elf.layout.content.discard_sections.is_empty()
        && elf.layout.section_ordering_script.is_none()
        && elf.script.script_sections.is_none()
        && args.common.inputs.iter().all(|input| {
            input.direct && !input.binary && !input.weak && !input.lazy && !input.whole_archive && input.group == 0
        })
}

/// Which refusal of an in-place patch admits inspection for re-placement.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Inspection {
    Churn,
    Small,
    Broad,
}

impl Inspection {
    #[expect(clippy::wildcard_enum_match_arm, reason = "only explicitly supported misses admit inspection")]
    pub fn for_miss(miss: &bald_fast_relink_plan::FastRelinkMiss) -> Option<Self> {
        use bald_fast_relink_plan::FastRelinkMiss as Miss;
        match miss {
            Miss::CommandChanged | Miss::ManifestRejected => Some(Self::Churn),
            Miss::PatchProofFailed | Miss::FoldingInputsChanged => Some(Self::Small),
            Miss::InspectionBytePolicy { .. } | Miss::InspectionFilePolicy { .. } | Miss::ResizeCountPolicy { .. } => {
                Some(Self::Broad)
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum GcMode {
    Disabled,
    Ordinary,
    General,
}
impl GcMode {
    pub fn of(args: &LinkArgs<'_, '_>) -> Self {
        if !args.elf.layout.gc_sections {
            Self::Disabled
        } else if ordinary_gc(args) {
            Self::Ordinary
        } else {
            Self::General
        }
    }
    pub fn enabled(self) -> bool {
        self != Self::Disabled
    }
}
