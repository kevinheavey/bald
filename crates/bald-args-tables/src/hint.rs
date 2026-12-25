//! Options that tune the linker, ask for its usual behaviour, or choose which
//! messages it shows, for the driver that follows GNU ld. None changes what
//! the program does.
use bald_args_common::GcReport;
use bald_args_elf::SortCommon;
use bald_args_state::{CommonState, ElfLayoutState, ElfLinkState, InputState, OptimizationState};
use bald_call_graph_types::CallGraphProfileSort;

/// What Bald says about the options that it only mentions.
pub const SECTION_ALIGN: &str = "--warn-section-align is ignored: bald does not report sections moved for alignment";
pub const TRADITIONAL_FORMAT: &str =
    "--traditional-format is ignored: bald writes its usual .eh_frame_hdr and merged tables";

pub enum Hint {
    /// Bald does this in any case, or has nothing to tune.
    Nothing,
    /// The libraries that a shared library needs do not join the link.
    OwnLibraries,
    /// `.deplibs` sections name no libraries.
    NamedLibraries,
    Verbose,
    HideCollected,
    QuickExit(bool),
    Fork,
    MixMachines,
    CheckSections(bool),
    KeepOrder,
    LittleEndian,
    ReadableCode,
    WarnOrder(bool),
    PlainAddends,
    ReadOnlySegment(bool),
    PltUnwindInfo(bool),
    FatObjects(bool),
    SharedFunctions,
    SharedData,
    WarnCommon(bool),
    WarnStack,
    WarnStackObjects,
    AllowStack,
    StackIsNoError,
    WarnWritableCode(bool),
    WritableCodeIsNoError,
    IndexForGdb(bool),
    IndexNames(bool),
    HideSkippedLibraries,
    CrossReference(bool),
    /// Whether to warn about text relocations. The policy of `--warn-textrel`
    /// replaces an earlier `-z text`.
    WarnTextRelocations {
        on: bool,
        policy: bool,
    },
    WarnBackwardReferences(bool),
    MangledNames(bool),
    TraditionalFormat,
    WarnSectionAlign,
    VerboseOrder,
    PlainStartup,
    OneThread,
    PlainMessages,
    ExeSuffix,
    ShowVersion,
    Statistics,
    Incremental(bool),
    LargeCommonsFirst,
    ListInputs,
    ListCollected,
    ListMemory,
}

impl Hint {
    pub fn parse(arg: &str) -> Option<Self> {
        Some(match arg {
            "-Qy"
            | "-flto"
            | "--no-android-memtag-note"
            | "--accept-unknown-input-arch"
            | "--no-accept-unknown-input-arch"
            | "--check-uleb128"
            | "--no-check-uleb128"
            | "--ctf-variables"
            | "--no-ctf-variables"
            | "--ctors-in-init-array"
            | "--detach"
            | "--no-detach"
            | "--disable-linker-version"
            | "--disable-multiple-abs-defs"
            | "--keep-files-mapped"
            | "--no-keep-files-mapped"
            | "--keep-memory"
            | "--no-keep-memory"
            | "--map-whole-files"
            | "--no-map-whole-files"
            | "--mmap-output-file"
            | "--no-mmap-output-file"
            | "--no-detect-odr-violations"
            | "--no-enum-size-warning"
            | "--no-wchar-size-warning"
            | "--no-print-map-discarded"
            | "--no-print-map-locals"
            | "--posix-fallocate"
            | "--no-posix-fallocate"
            | "--preread-archive-symbols"
            | "--reduce-memory-overheads"
            | "--strip-discarded"
            | "--no-strip-discarded"
            | "--strip-lto-sections"
            | "--text-reorder"
            | "--no-text-reorder"
            | "--vs-diagnostics"
            | "--warn-alternate-em"
            | "--warn-constructors"
            | "--no-warn-constructors"
            | "--warn-drop-version"
            | "--no-warn-drop-version"
            | "--warn-ifunc-textrel"
            | "--no-warn-ifunc-textrel"
            | "--warn-multiple-gp"
            | "--warn-once"
            | "--warn-search-mismatch"
            | "--xosegment"
            | "--no-xosegment" => Self::Nothing,
            "--no-copy-dt-needed-entries" | "--no-add-needed" => Self::OwnLibraries,
            "--no-dependent-libraries" => Self::NamedLibraries,
            "--verbose" => Self::Verbose,
            "--no-print-gc-sections" => Self::HideCollected,
            "--quick-exit" => Self::QuickExit(true),
            "--no-quick-exit" => Self::QuickExit(false),
            "--fork" => Self::Fork,
            "--no-warn-mismatch" => Self::MixMachines,
            "--check-sections" => Self::CheckSections(true),
            "--no-check-sections" => Self::CheckSections(false),
            "--no-call-graph-profile-sort" => Self::KeepOrder,
            "-EL" => Self::LittleEndian,
            "--no-execute-only" => Self::ReadableCode,
            "--warn-symbol-ordering" => Self::WarnOrder(true),
            "--no-warn-symbol-ordering" => Self::WarnOrder(false),
            "--no-apply-dynamic-relocs" => Self::PlainAddends,
            "--rosegment" => Self::ReadOnlySegment(true),
            "--no-rosegment" => Self::ReadOnlySegment(false),
            "--ld-generated-unwind-info" => Self::PltUnwindInfo(true),
            "--no-ld-generated-unwind-info" => Self::PltUnwindInfo(false),
            "--fat-lto-objects" => Self::FatObjects(true),
            "--no-fat-lto-objects" => Self::FatObjects(false),
            "--ignore-function-address-equality" => Self::SharedFunctions,
            "--ignore-data-address-equality" => Self::SharedData,
            "--warn-common" => Self::WarnCommon(true),
            "--no-warn-common" => Self::WarnCommon(false),
            "--warn-execstack" => Self::WarnStack,
            "--warn-execstack-objects" => Self::WarnStackObjects,
            "--no-warn-execstack" => Self::AllowStack,
            "--no-error-execstack" => Self::StackIsNoError,
            "--warn-rwx-segments" => Self::WarnWritableCode(true),
            "--no-warn-rwx-segments" => Self::WarnWritableCode(false),
            "--no-error-rwx-segments" => Self::WritableCodeIsNoError,
            "--gdb-index" => Self::IndexForGdb(true),
            "--no-gdb-index" => Self::IndexForGdb(false),
            "--debug-names" => Self::IndexNames(true),
            "--no-debug-names" => Self::IndexNames(false),
            "--no-warn-search-mismatch" => Self::HideSkippedLibraries,
            "--cref" => Self::CrossReference(true),
            "--no-cref" => Self::CrossReference(false),
            "--warn-textrel" => Self::WarnTextRelocations { on: true, policy: true },
            "--warn-shared-textrel" => Self::WarnTextRelocations { on: true, policy: false },
            "--no-warn-textrel" | "--no-warn-shared-textrel" => Self::WarnTextRelocations { on: false, policy: false },
            "--warn-backrefs" => Self::WarnBackwardReferences(true),
            "--no-warn-backrefs" => Self::WarnBackwardReferences(false),
            "--demangle" => Self::MangledNames(false),
            "--no-demangle" => Self::MangledNames(true),
            "--traditional-format" => Self::TraditionalFormat,
            "--warn-section-align" => Self::WarnSectionAlign,
            "--verbose-bp-section-orderer" => Self::VerboseOrder,
            "--no-bp-compression-sort-startup-functions" => Self::PlainStartup,
            "--no-threads" => Self::OneThread,
            "--no-color-diagnostics" => Self::PlainMessages,
            "--force-exe-suffix" => Self::ExeSuffix,
            "-g" => Self::Nothing,
            "-v" => Self::ShowVersion,
            "--stats" => Self::Statistics,
            "-t" | "--trace" => Self::ListInputs,
            "--print-gc-sections" => Self::ListCollected,
            "--print-memory-usage" => Self::ListMemory,
            "--sort-common" | "--sort_common" => Self::LargeCommonsFirst,
            "--incremental" => Self::Incremental(true),
            "--no-incremental" => Self::Incremental(false),
            _ => return None,
        })
    }

    pub fn set(
        self,
        input: &mut InputState<'_>,
        common: &mut CommonState<'_>,
        layout: &mut ElfLayoutState,
        link: &mut ElfLinkState,
        optimization: &mut OptimizationState,
    ) {
        let reports = &mut link.reports;
        match self {
            Self::Nothing => {}
            Self::OwnLibraries => input.copy_needed = false,
            Self::NamedLibraries => link.args.dependent_libraries = false,
            Self::Verbose => link.args.verbose = true,
            Self::HideCollected => link.args.gc_report = GcReport::Disabled,
            Self::QuickExit(on) => common.args.quick_exit = on,
            Self::Fork => common.args.fork = true,
            Self::MixMachines => link.z.flags.no_warn_mismatch = true,
            Self::CheckSections(on) => optimization.args.check_sections = on,
            Self::KeepOrder => optimization.args.call_graph_profile_sort = CallGraphProfileSort::None,
            Self::LittleEndian => optimization.args.big_endian = Some(false),
            Self::ReadableCode => optimization.args.execute_only = false,
            Self::WarnOrder(on) => layout.args.warn_symbol_ordering = on,
            Self::PlainAddends => layout.args.content.apply_dynamic_relocs = Some(false),
            Self::ReadOnlySegment(on) => {
                layout.args.rosegment = on;
                layout.args.control.gnu_rosegment = on;
            }
            Self::PltUnwindInfo(on) => layout.args.no_ld_generated_unwind_info = !on,
            Self::FatObjects(on) => link.args.fat_lto_objects = on,
            Self::SharedFunctions => {
                input.lld_options = true;
                layout.args.ignore_function_address_equality = true;
            }
            Self::SharedData => {
                input.lld_options = true;
                layout.args.ignore_data_address_equality = true;
            }
            Self::WarnCommon(on) => reports.common = Some(on),
            Self::WarnStack => {
                reports.stack = Some(true);
                reports.stack_explicit = Some(true);
            }
            Self::WarnStackObjects => {
                reports.stack = Some(true);
                reports.stack_explicit = Some(false);
            }
            Self::AllowStack => reports.stack = Some(false),
            Self::StackIsNoError => reports.stack_error = Some(false),
            Self::WarnWritableCode(true) => {
                reports.writable_code = Some(true);
                reports.writable_code_explicit = true;
            }
            Self::WarnWritableCode(false) => reports.writable_code = Some(false),
            Self::WritableCodeIsNoError => reports.writable_code_error = Some(false),
            Self::IndexForGdb(on) => reports.gdb_index = Some(on),
            Self::IndexNames(on) => reports.debug_names = Some(on),
            Self::HideSkippedLibraries => reports.hide_skipped_libraries = true,
            Self::CrossReference(on) => reports.cross_reference = Some(on),
            Self::WarnTextRelocations { on, policy } => {
                reports.text_relocations = Some(on);
                if policy && matches!(link.z.flags.notext, Some(false)) {
                    link.z.flags.notext = None;
                }
            }
            Self::WarnBackwardReferences(on) => {
                input.lld_options |= on;
                reports.backward_references = Some(on);
            }
            Self::MangledNames(on) => reports.mangled_names = Some(on),
            Self::TraditionalFormat => reports.traditional_format |= !common.args.no_warnings,
            Self::WarnSectionAlign => reports.section_align |= !common.args.no_warnings,
            Self::VerboseOrder => optimization.args.balanced_order.verbose = true,
            Self::PlainStartup => optimization.args.balanced_order.startup_compression = false,
            Self::OneThread => reports.one_thread = true,
            Self::PlainMessages => {
                input.lld_options = true;
                reports.plain_messages = true;
            }
            Self::ExeSuffix => reports.exe_suffix = true,
            Self::ShowVersion => common.print_version = true,
            Self::Statistics => common.args.stats = true,
            Self::ListInputs => common.args.trace = common.args.trace.saturating_add(1),
            Self::ListCollected => link.args.gc_report = GcReport::DefaultStream,
            Self::ListMemory => optimization.args.print_memory_usage = true,
            Self::LargeCommonsFirst => link.args.sort_common = SortCommon::Descending,
            Self::Incremental(on) => link.set_incremental(on),
        }
    }
}
