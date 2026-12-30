pub mod ifc;
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_definition_types::ModuleDefinition;
use std::path::PathBuf;

pub struct LoadedInputs<'link> {
    /// Use the same weak-default ordering in selection and final layout.
    pub msvc_weak: bool,
    /// MSVC contributions, with the object index for combined code generation.
    pub msvc_ltcg: Option<bald_coff_types::MsvcCodegen<usize>>,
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
    /// The archives of `paths` loaded whole.
    pub whole_archives: rustc_hash::FxHashSet<PathBuf>,
    pub thin_paths: Vec<PathBuf>,
    /// The files that options name, if they were read for the relink cache.
    pub option_files: rustc_hash::FxHashMap<PathBuf, &'link [u8]>,
    /// The `.res` inputs, archive members included, and their bytes.
    pub resource_paths: Vec<(PathBuf, &'link [u8])>,
    pub type_server_inputs: Vec<([u8; 16], PathBuf)>,
    pub type_facts: bald_pdb_type_facts::ahead::Ready,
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

use bald_args_common::CommonArgs;
use bald_args_pe::PeArgs;
use bald_pe_write_plan::IcfMode;

/// `/SUBSYSTEM:WINDOWS` (or GNU's `gui`) rather than a console image.
pub fn is_gui_subsystem(subsystem: Option<bald_args_pe::Subsystem>) -> bool {
    subsystem == Some(bald_args_pe::Subsystem::WINDOWS)
}

/// Format-neutral inputs the PE backend shares with the other drivers.
pub struct LinkRequest<'view, 'arg> {
    /// The expanded arguments, if they are those of this process.
    pub command_line: Option<&'view [&'view str]>,
    pub common: &'view CommonArgs<'arg>,
    pub script_sections: Option<&'view bald_script_sections::Sections>,
    pub section_starts: &'view [(String, u64)],
    /// The machines a script's `OUTPUT_FORMAT` and `OUTPUT_ARCH` name, each
    /// with its spelling.
    pub script_machines: Vec<(u16, &'view str)>,
    pub ignore_ir_undefined: bool,
    pub retry_archive_selection: bool,
    /// GNU-style PE options invoked through ld.lld retain LLD precedence.
    pub ld_lld: bool,
    pub worker_route: Option<bald_pool_policy::PeRoute>,
    pub output_transaction: &'view bald_output_io::OutputTransaction,
    pub noinhibit_exec: bool,
    pub gc_sections: bool,
    pub icf: IcfMode,
    pub incremental: bool,
    /// Whether `incremental` was asked for, not the default.
    pub incremental_requested: bool,
    pub options: &'view PeArgs,
    /// GNU `-Map FILE`, which a PE link writes as `/LLDMAP:FILE` would.
    pub print_map: bool,
    /// Where the link reports what it survived (`/FORCE`, ignored options).
    pub diagnostics: &'view bald_args_diagnostics::Diagnostics,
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
    /// GNU `--retain-symbols-file`: keep only the listed names in the COFF symbol table.
    pub retain_symbols: Option<&'view [Vec<u8>]>,
    /// GNU `-N`: writable `.text`.
    pub omagic: bool,
}

impl<'view> LinkRequest<'view, '_> {
    /// The assignments of a script and of implicit scripts, inside output
    /// sections too.
    fn script_assignments<'s>(
        &'s self,
        implicit: &'s [bald_script_expr::Assign],
    ) -> impl Iterator<Item = &'s bald_script_expr::Assign> {
        use bald_script_sections::{Command, SecCommand};
        let commands = self.script_sections.into_iter().flat_map(|script| script.commands().iter());
        let scripted = commands.flat_map(|command| {
            let (top, body) = match command {
                Command::Assign(a) => (Some(a), &[][..]),
                Command::Output(output) => (None, &output.body[..]),
                Command::Discard(_) | Command::Assert(..) => (None, &[][..]),
            };
            top.into_iter().chain(body.iter().filter_map(|body| match body {
                SecCommand::Assign(a) => Some(a),
                SecCommand::Input(_) | SecCommand::Data(_) | SecCommand::Fill(_) => None,
            }))
        });
        scripted.chain(implicit)
    }

    /// GNU ld: the names a script or an implicit script assigns, which
    /// open_input_bfds folds before choosing archive members that follow, so
    /// no member is extracted to define them. PROVIDE is left out: it defines
    /// a name only if something already refers to it there. The names of
    /// header fields are always defined.
    pub fn script_definitions(&self, implicit: &[bald_script_expr::Assign], gnu: bool, i386: bool) -> Vec<Vec<u8>> {
        if !gnu {
            return Vec::new();
        }
        let assigned = self.script_assignments(implicit).filter(|a| !a.provide && !a.is_dot());
        let header = bald_pe_image_base::gnu_header_names(i386).map(<[u8]>::to_vec);
        header.chain(assigned.map(|a| a.name.as_bytes().to_vec())).collect()
    }

    /// GNU ld: the names whose values those assignments read and no script
    /// defines, which it then wants from libraries.
    pub fn script_requests(&self, implicit: &[bald_script_expr::Assign], gnu: bool) -> Vec<Vec<u8>> {
        let mut names = Vec::new();
        for assignment in self.script_assignments(implicit).filter(|a| gnu && !a.provide) {
            assignment.expr.value_refs(&mut names);
        }
        if !names.is_empty() {
            let assigned: rustc_hash::FxHashSet<_> =
                self.script_assignments(implicit).map(|a| a.name.as_bytes()).collect();
            names.retain(|name| !assigned.contains(name));
        }
        names.into_iter().map(<[u8]>::to_vec).collect()
    }

    /// Resolve the same CodeView policy for fresh and incremental links.
    pub fn build_id(&self) -> bald_pe_write_types::BuildId {
        build_id(self.options.build_id, self.gnu_build_id, self.options.lld_link, self.ld_lld)
    }

    /// Where the image is written, which may differ from the command-line name.
    pub fn output(&self) -> &'view std::path::Path {
        &self.common.output
    }

    /// Both LLD personalities use LLD precedence and default image settings.
    pub fn lld(&self) -> bool {
        self.options.lld_link || self.ld_lld
    }

    pub fn allow_multiple_definitions(&self) -> bool {
        self.options.force_multiple || self.common.allow_multiple_def || self.noinhibit_exec
    }

    pub fn diagnose_duplicate_weak(&self) -> bool {
        self.options.lld_link && !self.options.allow_duplicate_weak.unwrap_or(self.options.lld_mingw)
    }

    /// Where `/MANIFEST` writes the manifest: `/MANIFESTFILE`, else beside the named image.
    pub fn manifest_path(&self) -> PathBuf {
        self.options.manifest_file.clone().unwrap_or_else(|| {
            let mut path = self.common.output_name.as_os_str().to_owned();
            path.push(".manifest");
            path.into()
        })
    }

    /// Only lld-link's Default mode honors implicit dependency manifests.
    pub fn implicit_manifest(&self) -> bool {
        self.lld() && !self.options.manifest_explicit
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
        .chain(self.options.manifest_side_by_side.then(|| self.manifest_path()))
        .chain(
            self.options.ltcg_outputs(self.output()).into_iter().flat_map(|(obj, db)| std::iter::once(obj).chain(db)),
        )
        .chain(self.map_files().map(std::path::Path::to_path_buf))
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
            && conventional(self.output(), &["exe", "dll"])
            && self.options.pdb.as_ref().map_or(record_patches, |path| conventional(path, &["pdb"]))
            && self.options.pdb_stripped.as_ref().is_none_or(|path| conventional(path, &["pdb"]))
    }

    pub fn side_output_conflict(&self) -> Option<&'static str> {
        let side_outputs = self.side_outputs();
        for (i, side) in side_outputs.iter().enumerate() {
            if side.as_path() == self.output() {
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
        std::iter::once(self.output())
            .chain(sides.iter().map(PathBuf::as_path).filter(|&path| path != stripped))
            .filter(|path| path.file_name().zip(stripped.file_name()).is_some_and(|(a, b)| equal(a, b)))
            .any(|path| key(path).zip(key(stripped)).is_some_and(|(a, b)| equal(a.as_os_str(), b.as_os_str())))
    }

    /// The import library lld-link writes beside an EXE that exports
    /// symbols, when neither `/implib` nor `/noimplib` says otherwise. A DLL's
    /// default is already `out_implib`.
    pub fn default_implib(&self) -> Option<std::path::PathBuf> {
        let options = &self.options;
        (options.lld_link && !options.lld_mingw && !self.common.shared && options.out_implib.is_none())
            .then(|| bald_args_pe::coff_output_with_extension(self.output(), "lib"))
            .filter(|path| path != self.output() && !options.no_implib)
    }

    /// Cache a possible dependency-derived manifest or default import library
    /// even when no directive or export is visible until inputs load. Missing
    /// optional outputs are sealed as missing.
    pub fn cache_side_outputs(&self) -> Vec<std::path::PathBuf> {
        let mut paths = self.side_outputs();
        paths.extend(self.optional_outputs());
        paths
    }

    /// The outputs of [`Self::cache_side_outputs`] that only some links with
    /// these options write: one there may be left from an earlier link.
    pub fn optional_outputs(&self) -> Vec<std::path::PathBuf> {
        let sides = self.side_outputs();
        let mut paths: Vec<_> = self.default_implib().filter(|path| !sides.contains(path)).into_iter().collect();
        if self.implicit_manifest() {
            let path = self.manifest_path();
            if !sides.contains(&path) && !paths.contains(&path) {
                paths.push(path);
            }
        }
        paths
    }

    /// Where the link map goes: each of `/LLDMAP`, `/MAP` and `-Map`, once.
    pub fn map_files(&self) -> impl Iterator<Item = &'view std::path::Path> {
        let lld = self.options.lld_map.as_deref();
        let msvc = self.options.map.as_deref();
        let gnu = self.common.map_file.as_deref();
        [lld, msvc.filter(|&p| Some(p) != lld), gnu.filter(|&p| Some(p) != lld && Some(p) != msvc)]
            .into_iter()
            .flatten()
    }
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

fn build_id(requested: bool, gnu: Option<GnuBuildId>, lld_link: bool, ld_lld: bool) -> bald_pe_write_types::BuildId {
    use bald_pe_write_types::BuildId;
    // Both LLD frontends generate their own GUID. Only the GNU-style
    // frontend translates a GNU build ID request into a hashed record.
    if !lld_link
        && !ld_lld
        && let Some(GnuBuildId::Fixed(guid)) = gnu
    {
        BuildId::Fixed(guid)
    } else if requested || !lld_link && gnu.is_some() {
        BuildId::Hashed
    } else {
        BuildId::Disabled
    }
}

#[test]
fn explicit_build_ids_only_fix_gnu_guids() {
    use bald_pe_write_types::BuildId::{Disabled, Fixed, Hashed};
    let guid = Some(GnuBuildId::Fixed([0xa5; 16]));
    assert_eq!(build_id(false, guid, false, false), Fixed([0xa5; 16]));
    assert_eq!(build_id(false, Some(GnuBuildId::Hashed), false, false), Hashed);
    assert_eq!(build_id(false, guid, false, true), Hashed);
    assert_eq!(build_id(false, guid, true, false), Disabled);
    assert_eq!(build_id(true, guid, true, false), Hashed);
    for lld in [false, true] {
        assert_eq!(build_id(false, None, lld, false), Disabled);
        assert_eq!(build_id(true, None, lld, false), Hashed);
    }
}
