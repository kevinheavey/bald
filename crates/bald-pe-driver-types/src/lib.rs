pub mod ifc;
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_definition_types::ModuleDefinition;
use std::path::PathBuf;

pub struct LoadedInputs<'link> {
    /// Extraction's name table, which the objects' name IDs refer to.
    pub symbol_names: Option<std::sync::Arc<dyn bald_coff::SymbolNames + 'link>>,
    pub implicit_assignments: Vec<bald_script_expr::Assign>,
    pub objects: Vec<CoffObject<'link>>,
    pub imports: Vec<ShortImport>,
    pub entry: String,
    pub paths: Vec<PathBuf>,
    /// Response-file inputs and their selection options.
    pub response_paths: Option<Vec<(&'static str, PathBuf)>>,
    /// The bytes of each of `paths`.
    pub datas: Vec<&'link [u8]>,
    pub thin_paths: Vec<PathBuf>,
    /// The `.res` inputs, archive members included, and their bytes.
    pub resource_paths: Vec<(PathBuf, &'link [u8])>,
    pub type_server_inputs: Vec<([u8; 16], PathBuf)>,
    pub module_definition: Option<ModuleDefinition>,
    pub explicit_exports: Vec<bald_pe_export_request::ExportRequest>,
    pub auto_import_names: Vec<Vec<u8>>,
    /// Exact linear GNU scan positions can be reused for import side effects.
    pub auto_import_linear: bool,
    /// LLD's symbol table knows the MinGW relocator, possibly only lazily.
    pub runtime_relocator_known: bool,
    pub auto_export_exclusions: rustc_hash::FxHashSet<Vec<u8>>,
    /// lld-link's inferred subsystem, when the command line gave none and
    /// the entry functions decide it.
    pub subsystem: Option<u16>,
    /// The live objects' `.drectve` image settings.
    pub settings: bald_pe_driver_directives::ImageSettings,
    pub warnings: Vec<bald_pe_warning::Warning>,
    /// `/lldemit:llvm` or `/lldemit:asm`: the files LTO emitted, which are
    /// the output instead of an image.
    pub lto_emitted: Option<Vec<(PathBuf, Vec<u8>)>>,
    /// Records what the next link's selection replay reads of the archive
    /// members, from the link's objects: a job for after the release.
    pub selection_facts: Option<SelectionFacts<'link>>,
}

/// Capture native input paths before whole archives expand into member display names.
pub fn response_inputs(
    paths: &[PathBuf],
    datas: &[&[u8]],
    whole: impl Iterator<Item = bool>,
) -> Vec<(&'static str, PathBuf)> {
    paths
        .iter()
        .zip(datas)
        .zip(whole)
        .map(|((path, data), whole)| {
            (if whole && bald_coff_archive::is_archive(data) { "/wholearchive:" } else { "" }, path.clone())
        })
        .collect()
}

/// `LoadedInputs::selection_facts`.
pub type SelectionFacts<'link> = Box<dyn FnOnce(&bald_par::Par, &[CoffObject<'link>]) + Send + 'link>;

use bald_args_common::Input;
use bald_args_pe::PeArgs;
use bald_pe_write_plan::IcfMode;

/// `/SUBSYSTEM:WINDOWS` (or GNU's `gui`) rather than a console image.
pub fn is_gui_subsystem(subsystem: Option<bald_args_pe::Subsystem>) -> bool {
    subsystem == Some(bald_args_pe::Subsystem::WINDOWS)
}

/// Format-neutral inputs the PE backend shares with the other drivers.
pub struct LinkRequest<'view, 'arg> {
    pub script_sections: Option<&'view bald_script_sections::Sections>,
    pub section_starts: &'view [(String, u64)],
    /// The machines a script's `OUTPUT_FORMAT` and `OUTPUT_ARCH` name, each
    /// with its spelling.
    pub script_machines: Vec<(u16, &'view str)>,
    pub ignore_ir_undefined: bool,
    pub stats: bool,
    pub retry_archive_selection: bool,
    /// GNU-style PE options invoked through ld.lld retain LLD precedence.
    pub ld_lld: bool,
    pub worker_route: Option<bald_pool_policy::PeRoute>,
    pub inputs: &'view [Input<'arg>],
    pub lib_dirs: &'view [std::path::PathBuf],
    pub output: &'view std::path::Path,
    /// `/out:` or `-o` as named: the DLL's own name and the manifest's
    /// base, wherever the image is written.
    pub output_name: &'view std::path::Path,
    pub output_transaction: &'view bald_output_io::OutputTransaction,
    pub entry: &'view str,
    pub entry_explicit: bool,
    pub shared: bool,
    pub image_base: Option<u64>,
    pub allow_multiple_definition: bool,
    pub noinhibit_exec: bool,
    pub gc_sections: bool,
    pub icf: IcfMode,
    pub incremental: bool,
    pub llvm_options: &'view [String],
    pub options: &'view PeArgs,
    /// GNU `-Map FILE`, which a PE link writes as `/LLDMAP:FILE` would.
    pub print_map: bool,
    pub map_file: Option<&'view std::path::Path>,
    /// Where the link reports what it survived (`/FORCE`, ignored options).
    pub diagnostics: &'view bald_args_diagnostics::Diagnostics,
    /// `-S`: no DWARF in a GNU-style image.
    pub strip_debug: bool,
    /// `-s`: no DWARF or COFF symbol table in a GNU-style image.
    pub strip_all: bool,
    /// GNU `-u`/`--undefined` roots, `--wrap` symbols, and `--defsym`
    /// absolute values and aliases.
    pub undefined: &'view [bald_script_name::Name],
    /// GNU `--require-defined`: the subset of `undefined` that must be
    /// defined by the end of the link.
    pub require_defined: &'view [String],
    /// GNU `--version-script`, which hides automatic exports.
    pub version_script: Option<&'view bald_version_script::VersionScript>,
    pub wrap: &'view [String],
    pub defsyms: &'view [(String, u64)],
    pub defsym_aliases: &'view [(String, String)],
    /// GNU `--build-id`: a CodeView record without a PDB, as GNU ld writes
    /// it.
    pub gnu_build_id: Option<GnuBuildId>,
    /// GNU `-x`, `--retain-symbols-file` and `-N`: no local symbols in the
    /// COFF symbol table, only the listed names in it, a writable `.text`.
    pub discard_locals: bool,
    pub retain_symbols: Option<&'view [Vec<u8>]>,
    pub omagic: bool,
}

impl<'view> LinkRequest<'view, '_> {
    /// Both GNU-style drivers honor section GC even with the incremental layout.
    pub fn gnu_gc(&self) -> bool {
        self.gc_sections && !self.options.lld_link
    }

    /// The PDB, import library, .def and manifest outputs written beside
    /// the image.
    pub fn side_outputs(&self) -> Vec<std::path::PathBuf> {
        [
            &self.options.pdb,
            &self.options.pdb_stripped,
            &self.options.out_implib,
            &self.options.output_def,
            &self.options.base_file,
        ]
        .into_iter()
        .flatten()
        .cloned()
        .chain(manifest_path(self.options, self.output_name))
        .chain(self.map_files().into_iter().map(std::path::Path::to_path_buf))
        .collect()
    }

    pub fn can_overlap_output_writes(&self, record_patches: bool, threads: usize) -> bool {
        // Conventional suffixes guarantee distinct final path components even on
        // case-insensitive Windows filesystems and through aliased parent paths.
        // Unusual names and alternate data streams retain serialized output.
        let conventional = |path: &std::path::Path, extensions: &[&str]| {
            path.file_name().is_some_and(|name| !name.to_string_lossy().contains(':'))
                && path
                    .extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|e| extensions.iter().any(|allowed| e.eq_ignore_ascii_case(allowed)))
        };
        cfg!(any(windows, target_os = "linux"))
            && threads > 1
            && conventional(self.output, &["exe", "dll"])
            && self.options.pdb.as_ref().map_or(record_patches, |path| conventional(path, &["pdb"]))
            && self.options.pdb_stripped.as_ref().is_none_or(|path| conventional(path, &["pdb"]))
    }

    pub fn side_output_conflict(&self) -> Option<&'static str> {
        let side_outputs = self.side_outputs();
        for (i, side) in side_outputs.iter().enumerate() {
            if side.as_path() == self.output {
                return Some("PE side-output path must differ from the image output path");
            }
            if side_outputs[..i].contains(side) {
                return Some("PE side-output paths must be distinct");
            }
        }
        if self.stripped_destination_collides(&side_outputs) {
            return Some("stripped PDB path must be distinct from the image and other side-output paths");
        }
        None
    }

    /// Reject alternate spellings of the stripped PDB's destination before
    /// either PDB can be staged, including case aliases on Windows.
    fn stripped_destination_collides(&self, sides: &[std::path::PathBuf]) -> bool {
        use std::path::{Path, PathBuf};

        fn key(path: &Path) -> Option<PathBuf> {
            let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
            Some(std::fs::canonicalize(parent).ok()?.join(path.file_name()?))
        }

        let Some(stripped) = self.options.pdb_stripped.as_deref() else { return false };
        let equal = |a: &std::ffi::OsStr, b: &std::ffi::OsStr| {
            if cfg!(windows) { a.eq_ignore_ascii_case(b) } else { a == b }
        };
        std::iter::once(self.output)
            .chain(sides.iter().map(PathBuf::as_path).filter(|&path| path != stripped))
            .filter(|path| path.file_name().zip(stripped.file_name()).is_some_and(|(a, b)| equal(a, b)))
            .any(|path| key(path).zip(key(stripped)).is_some_and(|(a, b)| equal(a.as_os_str(), b.as_os_str())))
    }

    /// Cache a possible dependency-derived manifest even when no directive is
    /// visible until inputs load. Missing optional outputs are sealed as missing.
    pub fn cache_side_outputs(&self) -> Vec<std::path::PathBuf> {
        let mut paths = self.side_outputs();
        if let Some(path) = dependency_manifest_path(self.options, self.output_name)
            && !paths.contains(&path)
        {
            paths.push(path);
        }
        paths
    }

    /// Where the link map goes: each of `/LLDMAP`, `/MAP` and `-Map`, once.
    pub fn map_files(&self) -> Vec<&'view std::path::Path> {
        let mut paths: Vec<&std::path::Path> = Vec::new();
        for path in [self.options.lld_map.as_deref(), self.options.map.as_deref(), self.map_file].into_iter().flatten()
        {
            if !paths.contains(&path) {
                paths.push(path);
            }
        }
        paths
    }
}

/// Where `/MANIFEST` writes the manifest: `/MANIFESTFILE`, else beside the image.
pub fn manifest_path(options: &PeArgs, output: &std::path::Path) -> Option<PathBuf> {
    options.manifest_side_by_side.then(|| {
        options.manifest_file.clone().unwrap_or_else(|| {
            let mut path = output.as_os_str().to_owned();
            path.push(".manifest");
            path.into()
        })
    })
}

/// Implicit dependency manifests apply only to lld-link's Default mode.
pub fn dependency_manifest_path(options: &PeArgs, output: &std::path::Path) -> Option<PathBuf> {
    (options.lld_link && !options.manifest_explicit).then(|| {
        options.manifest_file.clone().unwrap_or_else(|| {
            let mut path = output.as_os_str().to_owned();
            path.push(".manifest");
            path.into()
        })
    })
}

pub fn with_implicit_assignments(
    sections: Option<&bald_script_sections::Sections>,
    implicit_assignments: Vec<bald_script_expr::Assign>,
) -> Option<bald_script_sections::Sections> {
    let mut script_sections = sections.cloned();
    if !implicit_assignments.is_empty() {
        let script = script_sections.get_or_insert_with(|| {
            let mut sections = bald_script_sections::Sections::from_parsed(
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            );
            sections.default_precedes = true;
            sections
        });
        script.edit_commands(|commands| {
            commands.extend(implicit_assignments.into_iter().map(bald_script_sections::Command::Assign))
        });
    }
    script_sections
}

/// The GUID of GNU `--build-id`'s CodeView record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GnuBuildId {
    /// A hash of the output.
    Hashed,
    /// The GUID the style fixes (`0x<hex>`, `uuid`).
    Fixed([u8; 16]),
}

impl GnuBuildId {
    /// The GUID the style fixes, if it fixes one.
    pub fn guid(self) -> Option<[u8; 16]> {
        match self {
            Self::Hashed => None,
            Self::Fixed(guid) => Some(guid),
        }
    }
}

/// GNU ld: the names a script assigns outside any output section and
/// PROVIDE, which open_input_bfds folds before choosing archive members, so
/// no member is extracted to define them.
pub fn script_definitions(sections: Option<&bald_script_sections::Sections>, gnu: bool) -> Vec<Vec<u8>> {
    let commands = sections.filter(|_| gnu).into_iter().flat_map(|script| script.commands().iter());
    let top = commands.filter_map(|command| match command {
        bald_script_sections::Command::Assign(a) => (!a.provide && !a.is_dot_marker()).then(|| a.name.as_bytes()),
        bald_script_sections::Command::Output(_)
        | bald_script_sections::Command::Discard(_)
        | bald_script_sections::Command::Assert(..) => None,
    });
    top.map(<[u8]>::to_vec).collect()
}
