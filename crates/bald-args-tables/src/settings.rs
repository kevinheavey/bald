//! Options without a value that only choose a setting. The last one of a kind wins.
use bald_args_common::IcfArg;
use bald_args_elf::{Bsymbolic, Unresolved};
use bald_args_state::{
    CommonState, ElfDynamicState, ElfLayoutState, ElfLinkState, IcfRequest, InputState, OptimizationState,
};
use bald_args_unresolved::Severity;
use bald_elf_types::DF_1_GROUP;

#[derive(Clone, Copy)]
pub enum Setting {
    ExportDynamic(bool),
    /// DT_RUNPATH instead of DT_RPATH.
    RunPath(bool),
    Symbolic(Bsymbolic),
    UniqueSymbols(bool),
    /// Whether each name of a version script needs a definition.
    StrictVersions(bool),
    /// Whether shared libraries may have undefined references.
    OpenLibraries(bool),
    /// `--no-undefined`, which is `-z defs`.
    Defined,
    MultipleDefinitions(bool),
    /// Whether an archive member that defines a common symbol is extracted to
    /// upgrade it. GNU ld does so, LLD only if asked.
    ArchiveCommons(bool),
    Relax(bool),
    EmitRelocs,
    NoFolding,
    ReportFolds(bool),
    /// Name no dynamic linker by default.
    NoDynamicLinker,
    /// The loader looks names up in this library's group first, so nothing may stay undefined.
    Group,
    /// Whether an undefined name is only a warning.
    WarnUndefined(bool),
    PrintMap,
    NoStandardLibraries,
    /// Bald always writes the PLT that this option of 32-bit PowerPC asks for.
    SecurePlt,
}

impl Setting {
    pub fn parse(arg: &str) -> Option<Self> {
        Some(match arg {
            "-E" | "--export-dynamic" | "-export-dynamic" => Self::ExportDynamic(true),
            "--no-export-dynamic" => Self::ExportDynamic(false),
            "--enable-new-dtags" => Self::RunPath(true),
            "--disable-new-dtags" => Self::RunPath(false),
            "-Bno-symbolic" => Self::Symbolic(Bsymbolic::Off),
            "-Bsymbolic" => Self::Symbolic(Bsymbolic::All),
            "-Bsymbolic-functions" => Self::Symbolic(Bsymbolic::Functions),
            "--Bsymbolic-non-weak" | "-Bsymbolic-non-weak" => Self::Symbolic(Bsymbolic::NonWeak),
            "--Bsymbolic-non-weak-functions" | "-Bsymbolic-non-weak-functions" => {
                Self::Symbolic(Bsymbolic::NonWeakFunctions)
            }
            "--gnu-unique" => Self::UniqueSymbols(true),
            "--no-gnu-unique" => Self::UniqueSymbols(false),
            "--no-undefined-version" => Self::StrictVersions(true),
            "--undefined-version" => Self::StrictVersions(false),
            "--allow-shlib-undefined" => Self::OpenLibraries(true),
            "--no-allow-shlib-undefined" => Self::OpenLibraries(false),
            "--no-undefined" | "-no-undefined" => Self::Defined,
            "--allow-multiple-definition" => Self::MultipleDefinitions(true),
            "--no-allow-multiple-definition" => Self::MultipleDefinitions(false),
            "--fortran-common" => Self::ArchiveCommons(true),
            "--no-fortran-common" => Self::ArchiveCommons(false),
            "--relax" => Self::Relax(true),
            "--no-relax" => Self::Relax(false),
            "-q" | "--emit-relocs" => Self::EmitRelocs,
            "--no-icf" => Self::NoFolding,
            "--print-icf-sections" => Self::ReportFolds(true),
            "--no-print-icf-sections" => Self::ReportFolds(false),
            "--no-dynamic-linker" => Self::NoDynamicLinker,
            "-Bgroup" => Self::Group,
            "--warn-unresolved-symbols" => Self::WarnUndefined(true),
            "--error-unresolved-symbols" => Self::WarnUndefined(false),
            "-M" | "--print-map" => Self::PrintMap,
            "-nostdlib" => Self::NoStandardLibraries,
            "--secure-plt" => Self::SecurePlt,
            _ => return None,
        })
    }

    #[expect(clippy::too_many_arguments, reason = "the parts of the parser state that these options change")]
    pub fn set(
        self,
        input: &mut InputState<'_>,
        common: &mut CommonState<'_>,
        layout: &mut ElfLayoutState,
        link: &mut ElfLinkState,
        dynamic: &mut ElfDynamicState,
        optimization: &mut OptimizationState,
    ) {
        match self {
            Self::ExportDynamic(on) => link.args.export_dynamic = on,
            Self::RunPath(on) => dynamic.args.legacy_rpath = !on,
            Self::Symbolic(binding) => dynamic.args.bsymbolic = binding,
            Self::UniqueSymbols(on) => link.args.gnu_unique = on,
            Self::StrictVersions(on) => dynamic.args.no_undefined_version = on,
            Self::OpenLibraries(on) => link.z.unresolved.set_allow_shlib_undefined(on),
            Self::Defined => link.z.unresolved.set_defs(),
            Self::MultipleDefinitions(true) => link.z.multiple_definitions.set_long_option::<true>(),
            Self::MultipleDefinitions(false) => link.z.multiple_definitions.set_long_option::<false>(),
            Self::ArchiveCommons(on) => {
                input.lld_options = true;
                link.args.fortran_common = Some(on);
            }
            Self::Relax(on) => optimization.args.relax = on,
            Self::EmitRelocs => optimization.args.emit_relocs = true,
            Self::NoFolding => common.icf = IcfRequest::Mode(IcfArg::None),
            Self::ReportFolds(on) => layout.args.print_icf_sections = on,
            Self::NoDynamicLinker => layout.args.dynamic_linker.clear(),
            Self::Group => {
                link.z.flags.dt_flags_1 |= DF_1_GROUP;
                link.z.unresolved.set_mode(Unresolved::ReportAll);
            }
            Self::WarnUndefined(true) => link.unresolved_diagnostics.severity = Severity::Warning,
            Self::WarnUndefined(false) => link.unresolved_diagnostics.severity = Severity::Error,
            Self::PrintMap => {
                common.args.map_file = None;
                common.print_map = true;
            }
            Self::NoStandardLibraries => common.information.no_standard_libraries = true,
            Self::SecurePlt => {}
        }
    }
}
