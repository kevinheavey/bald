pub mod entry;
use bald_msvc_profile::{Mode, Options, Training};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// lld-link treats the final dot in a filename as the start of its extension,
/// including a dot at the start of the name (e.g. `.obj` becomes `.exe`).
pub fn coff_output_with_extension(path: &Path, extension: &str) -> PathBuf {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::{OsStrExt, OsStringExt};
        std::ffi::OsString::from_vec(coff_name(path.as_os_str().as_bytes(), extension.as_bytes())).into()
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::{OsStrExt, OsStringExt};
        let units: Vec<u16> = path.as_os_str().encode_wide().collect();
        let mut name = std::ffi::OsString::from_wide(coff_stem(&units));
        name.push(".");
        name.push(extension);
        name.into()
    }
}

#[cfg(unix)]
fn coff_name(path: &[u8], extension: &[u8]) -> Vec<u8> {
    let mut name = coff_stem(path).to_vec();
    name.push(b'.');
    name.extend_from_slice(extension);
    name
}

/// `path` up to the final dot in its filename, if it has one.
fn coff_stem<T: Copy + PartialEq + From<u8>>(path: &[T]) -> &[T] {
    let is = |unit: T, byte: u8| unit == T::from(byte);
    let separator = |unit| is(unit, b'/') || cfg!(windows) && is(unit, b'\\');
    let boundary = path.iter().rposition(|&unit| is(unit, b'.') || separator(unit));
    &path[..boundary.filter(|&at| is(path[at], b'.')).unwrap_or(path.len())]
}

/// An option's name, and the value that `separator` joins to it.
pub fn split_value(word: &str, separator: char) -> (&str, Option<&str>) {
    match word.split_once(separator) {
        Some((name, value)) => (name, Some(value)),
        None => (word, None),
    }
}

/// First incompatible GNU option for each target when inputs determine the PE machine.
#[derive(Default)]
pub struct EmulationOptions {
    invalid_on_i386: Option<Box<str>>,
    invalid_on_pep: Option<Box<str>>,
}

impl EmulationOptions {
    /// Reject at the option when the command selected a GNU x86 emulation.
    /// Otherwise retain the first incompatible spelling for each possible machine.
    pub fn check_or_record<'a>(&mut self, option: &str, spelling: &'a str, i386: Option<bool>) -> Result<(), &'a str> {
        let invalid_on_i386 = match option {
            "--high-entropy-va" | "--disable-high-entropy-va" | "--no-high-entropy-va" => true,
            // pe.em spells it `pe`, pep.em `pep`; neither takes the other's.
            "--enable-extra-pep-debug" => true,
            "--large-address-aware" | "--disable-large-address-aware" | "--enable-extra-pe-debug" => false,
            _ if option.starts_with("--enable-auto-image-base=") => false,
            _ => return Ok(()),
        };
        if let Some(i386) = i386 {
            return if i386 == invalid_on_i386 { Err(spelling) } else { Ok(()) };
        }
        let first = if invalid_on_i386 { &mut self.invalid_on_i386 } else { &mut self.invalid_on_pep };
        first.get_or_insert_with(|| spelling.into());
        Ok(())
    }

    pub fn invalid_for(&self, i386: bool) -> Option<&str> {
        if i386 { self.invalid_on_i386.as_deref() } else { self.invalid_on_pep.as_deref() }
    }
}

/// PE optional-header settings before target and driver defaults are applied.
#[derive(Clone, Copy)]
pub struct HeaderArgs {
    pub stack_reserve: u64,
    pub stack_commit: u64,
    pub heap_reserve: u64,
    pub heap_commit: u64,
    pub os_version: (u16, u16),
    /// Which header settings a GNU spelling gave (`explicit` bits); the
    /// rest take GNU ld's defaults in a GNU-style link.
    pub gnu_explicit: u8,
    pub image_version: (u16, u16),
    pub subsystem_version: (u16, u16),
    /// Last explicit value of each component across subsystem names and numeric switches.
    /// MinGW uses this pair if any OS or subsystem component switch occurs.
    pub mingw_subsystem_version: (u16, u16),
    pub mingw_version_components: bool,
    pub file_alignment: u32,
    pub section_alignment: u32,
    pub nx_compat: bool,
    /// `/HIGHENTROPYVA[:NO]` (on by default for 64-bit images).
    pub high_entropy_va: bool,
    /// `/ALLOWBIND[:NO]`, `/ALLOWISOLATION[:NO]`, `/APPCONTAINER[:NO]`,
    /// `/INTEGRITYCHECK[:NO]`.
    pub allow_bind: bool,
    pub allow_isolation: bool,
    pub app_container: bool,
    pub integrity_check: bool,
}

impl Default for HeaderArgs {
    fn default() -> Self {
        Self {
            stack_reserve: 0x10_0000,
            stack_commit: 0x1000,
            heap_reserve: 0x10_0000,
            heap_commit: 0x1000,
            os_version: (6, 0),
            gnu_explicit: 0,
            image_version: (0, 0),
            subsystem_version: (6, 0),
            mingw_subsystem_version: (6, 0),
            mingw_version_components: false,
            file_alignment: 0x200,
            section_alignment: 0x1000,
            nx_compat: true,
            high_entropy_va: true,
            allow_bind: true,
            allow_isolation: true,
            app_container: false,
            integrity_check: false,
        }
    }
}

impl HeaderArgs {
    /// The header setting that a `/NAME[:NO]` switch replaces.
    pub fn choice(&mut self, name: &str) -> Option<&mut bool> {
        Some(match name {
            "highentropyva" => &mut self.high_entropy_va,
            "allowbind" => &mut self.allow_bind,
            "allowisolation" => &mut self.allow_isolation,
            "appcontainer" => &mut self.app_container,
            "integritycheck" => &mut self.integrity_check,
            _ => return None,
        })
    }
}

pub struct ManifestUac {
    pub enabled: bool,
    /// `/MANIFESTUAC:level=... uiAccess=...`, quotes and all, as lld-link
    /// copies them into the manifest.
    pub level: String,
    pub ui_access: String,
}

impl Default for ManifestUac {
    fn default() -> Self {
        Self { enabled: true, level: "'asInvoker'".into(), ui_access: "'false'".into() }
    }
}

/// Only the bare switch depends on the eventual output machine. An
/// explicit byte count uses the entire u32 range.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FunctionPadding {
    #[default]
    Disabled,
    MachineDefault,
    Bytes(u32),
}

/// Defer diagnostics until the final backend is known. An explicit LINK
/// receives the original options, including toolset-specific extensions.
pub type MsvcProfile = Result<Options, &'static str>;

#[derive(Default)]
pub struct PeArgs {
    pub force_exe_suffix: bool,
    /// Without an explicit request GNU data imports are discovered on demand.
    /// /lldmingw supplies its default only if neither auto-import switch was given.
    pub auto_import: Option<bool>,
    /// lld-link's `-lldmingw`, which lld's MinGW driver passes: MinGW
    /// semantics (auto-import, and a DLL without exports exports all).
    pub lld_mingw: bool,
    /// GNU --dll without an active -shared selects a DLL without auto-export.
    pub gnu_dll_only: bool,
    pub gnu_dll: bool,
    /// Packed warning-policy state; use the named accessors below.
    pub warning_flags: u8,
    /// lld-link's warning when it turns an explicit `/incremental` off.
    pub incremental_ignored: Option<&'static str>,
    /// GNU ld's i386 stdcall export options (`--kill-at`,
    /// `--add-stdcall-alias`, `--disable-stdcall-fixup`).
    pub stdcall: bald_pe_write_types::StdcallExports,
    /// `--enable-auto-image-base`: a DLL's base comes from a hash of its
    /// output name, as GNU ld derives it.
    pub auto_image_base: bool,
    /// GNU ld i386's `--enable-auto-image-base=VALUE`: where the range starts.
    pub auto_image_base_start: Option<u64>,
    /// GNU ld's `--no-default-excludes`: no built-in automatic-export filter.
    pub no_default_excludes: bool,
    pub disable_runtime_pseudo_reloc: bool,
    /// Set while GNU's `--enable-runtime-pseudo-reloc-v1` is the last
    /// pseudo-relocation choice; it is refused once parsing ends.
    pub runtime_pseudo_reloc_v1: bool,
    /// Explicit backend for experimental MSVC /GL input.
    pub msvc_ltcg: Option<PathBuf>,
    pub msvc_pgd_link: Option<PathBuf>,
    pub msvc_c2: bool,
    pub msvc_bc26: bool,
    /// An explicit --cache=0 also disables the private PGO object cache.
    pub msvc_cache_disabled: bool,
    /// Explicit LINK may only cache its private object, never a final image.
    pub msvc_link_cache: Option<String>,
    pub msvc_profile: Option<MsvcProfile>,
    pub msvc_pgd: Option<PathBuf>,
    /// /LTCG:OFF lowers each selected /GL input separately.
    pub msvc_ltcg_off: bool,
    pub msvc_ltcg_status: bool,
    /// /LTCG:INCREMENTAL selects C2's incremental code generation strategy.
    /// Independent of PE incremental linking and Bald's relink cache.
    pub msvc_incremental_codegen: bool,
    /// /LTCGOUT names C2's native object, independently of the image.
    pub msvc_ltcg_out: Option<PathBuf>,
    pub lto_library: Option<PathBuf>,
    pub lto_adapter: Option<PathBuf>,
    pub vfs_overlay: Option<PathBuf>,
    pub lto_cache: Option<PathBuf>,
    /// lld-link's `/opt:lldltojobs=`, `/opt:lldltocgo=`,
    /// `/opt:lldltopartitions=` and `/lldltocachepolicy:`.
    pub lto_tuning: bald_llvm_lto_types::Tuning,
    pub machine: Option<u16>,
    /// SDK paths provisionally chosen before the first input supplies a machine.
    pub provisional_sysroot_dirs: Vec<PathBuf>,
    pub timestamp: u32,
    pub timestamp_explicit: bool,
    /// lld-link's /DEBUG[:FULL|GHASH|NOGHASH]: write a PDB.
    pub debug: bool,
    /// lld-link's /DEBUG (but NODWARF): keep the inputs' DWARF sections.
    pub debug_dwarf: bool,
    /// lld-link's /DEBUG:DWARF or /DEBUG:SYMTAB: write the COFF symbol table.
    pub debug_symtab: bool,
    /// Some /DEBUG since the last /DEBUG:NONE turns lld-link's default
    /// /OPT:REF off.
    pub debug_keep_sections: bool,
    /// lld-link's config->debug: some /DEBUG value since the last NONE is
    /// FULL, GHASH, NOGHASH, FASTLINK or DWARF. The image has a CodeView
    /// debug directory entry, all zeros without a PDB.
    pub debug_directory: bool,
    /// Some /DEBUG value, even one a later NONE undid, is DWARF: lld-link
    /// then does not warn of long section names.
    pub debug_dwarf_given: bool,
    pub pdb_page_size: Option<u32>,
    pub pdb_alt_path: Option<String>,
    pub pdb_source_path: Option<PathBuf>,
    pub natvis: Vec<PathBuf>,
    /// The Natvis and module-definition files (rustc's per-link copies) the
    /// relink argument digest covers by their contents for this link.
    pub hashed_files: Vec<PathBuf>,
    pub delay_load: Vec<String>,
    /// `/DELAY:UNLOAD`: write unload copies of the delay IATs.
    pub delay_unload: bool,
    pub no_call_graph_profile_sort: bool,
    pub call_graph_order_file: bool,
    pub call_graph_order: Vec<bald_call_graph_types::NamedCallGraphEdge>,
    pub guard_cf: bool,
    /// `/safeseh[:no]`; None is lld-link's default (on for x86 but MinGW).
    pub safe_seh: Option<bool>,
    /// `/noseh`: the image has no exception handlers (IMAGE_DLLCHARACTERISTICS_NO_SEH).
    pub no_seh: bool,
    pub guard_longjmp: bool,
    pub guard_ehcont: bool,
    pub cet_compat: bool,
    pub fixed: bool,
    pub dynamic_base: Option<bool>,
    pub manifest_embed: bool,
    pub manifest_id: Option<u16>,
    pub uac: ManifestUac,
    pub manifest_inputs: Vec<PathBuf>,
    /// `/MANIFEST`: write the manifest beside the image, to `manifest_file`
    /// or `<output>.manifest`, for a later `mt.exe` step.
    pub manifest_side_by_side: bool,
    /// An explicit /manifest[:...] overrides dependency-derived defaults.
    pub manifest_explicit: bool,
    pub manifest_file: Option<PathBuf>,
    /// `/MANIFESTDEPENDENCY` values from the command line.
    pub manifest_dependencies: Vec<String>,
    pub directives: Vec<String>,
    pub ignore_env: bool,
    /// GNU ld's `--dll-search-prefix`: `-lNAME` also finds `<prefix>NAME.dll`
    /// ahead of `libNAME.dll` and `NAME.dll`.
    pub dll_search_prefix: Option<String>,
    /// `/NOENTRY`: a DLL with no entry point (resources only, or no CRT).
    pub entry: entry::Selection,
    /// `/DEMANGLE:NO`: keep decorated names in the map.
    pub no_demangle: bool,
    pub profile: bool,
    /// `--subsystem <name>`: Windows PE subsystem (console/windows/...).
    pub subsystem: Option<Subsystem>,
    pub header: HeaderArgs,
    /// PE emulation-specific switches, validated after target selection.
    pub gnu_emulation_options: EmulationOptions,
    /// `--pdb FILE`: emit a PE CodeView record and the matching PDB file.
    pub pdb: Option<PathBuf>,
    pub ifc_debug_records: bool,
    pub ifc_maps: Vec<PathBuf>,
    pub pdb_stripped: Option<PathBuf>,
    /// GNU ld's `--base-file FILE`: the base relocations' RVAs, as 64-bit
    /// little-endian words, for dlltool.
    pub base_file: Option<PathBuf>,
    /// `/LLDMAP[:FILE]`: write lld-link's text link map. An empty path,
    /// until the command line is finished, stands for the output's `.map`.
    pub lld_map: Option<PathBuf>,
    /// `/MAP[:FILE]`, resolved as `lld_map` is: lld-link's link.exe-style
    /// map.
    pub map: Option<PathBuf>,
    /// `/MAPINFO:EXPORTS`: `/MAP` lists the exports.
    pub map_exports: bool,
    /// ld.lld ignores an empty `--out-implib=`; GNU ld keeps it and fails to
    /// open it when it writes an import library.
    pub out_implib: Option<PathBuf>,
    pub support_old_code: bool,
    pub compat_implib: bool,
    pub output_def: Option<PathBuf>,
    /// The `.def` file came from lld-link's `-output-def:`, written in its
    /// format rather than GNU ld's.
    pub lld_output_def: bool,
    pub export_all_symbols: bool,
    /// `--exclude-all-symbols`: no automatic export of every symbol.
    pub exclude_all_symbols: bool,
    pub excluded_symbols: Vec<String>,
    pub excluded_libraries: Vec<String>,
    /// Explicit PE exports from `/EXPORT:<spec>` or `--export <spec>`.
    pub exports: Vec<String>,
    /// Module-definition inputs named explicitly with `/DEF:<path>`.
    pub definitions: Vec<PathBuf>,
    /// The first GNU ld PE-emulation option given (`--dynamicbase`), which
    /// an ELF link refuses as GNU ld's ELF emulations do.
    pub gnu_pe_option: Option<String>,
    /// ld.lld's MinGW `--[no-]guard-cf` and `--[no-]guard-longjmp`, the
    /// last of each, which decide lld-link's `/guard:` once all are read.
    pub mingw_guard: (Option<bool>, Option<bool>),
    /// GNU ld's `--disable-long-section-names`: section headers keep the
    /// first 8 bytes of each name, and the string table none.
    pub short_section_names: Option<bool>,
    /// lld-link's `/STUB:file`: the image's DOS program.
    pub stub: Option<PathBuf>,
    /// lld-link's `/print-search-paths`.
    pub print_search_paths: bool,
    /// lld-link's `/SECTIONLAYOUT:file`.
    pub section_layout: Option<PathBuf>,
    /// lld-link's `/lld-allow-duplicate-weak[:no]` (its MinGW mode's
    /// default).
    pub allow_duplicate_weak: Option<bool>,
    /// lld-link's `/fat-lto-objects`: link a fat object's `.llvm.lto`
    /// bitcode rather than its machine code.
    pub fat_lto_objects: bool,
    /// lld-link's `/PDBSTREAM:name=file`, the last file for each name.
    pub pdb_streams: Vec<(String, PathBuf)>,
    /// lld-link's `/PRINT-SYMBOL-ORDER:file`.
    pub print_symbol_order: Option<PathBuf>,
    /// GNU ld's `--exclude-modules-for-implib`: objects not auto-exported,
    /// which the import library carries whole.
    pub excluded_modules: Vec<String>,
    /// GNU ld's `--[no-]leading-underscore`, the last given.
    pub leading_underscore: Option<bool>,
    /// None: the target's default (on for 64-bit images, off for i386).
    pub large_address_aware: Option<bool>,
    /// `-nostdlib`: suppress libraries requested by COFF `/DEFAULTLIB:`
    /// directives.
    pub no_default_libraries: bool,
    /// An lld-link (MSVC-style) invocation rather than a GNU/MinGW one: the
    /// program is named `lld-link` or `link`, or the command line uses a
    /// recognised `/option`. Selects lld-link's defaults (see `pe_defaults`).
    pub lld_link: bool,
    /// Native Microsoft-style input selection (explicit lld-link keeps its own policy).
    pub native_msvc: bool,
    /// `/TSAWARE[:NO]`; `None` is lld-link's default (on for EXEs).
    pub terminal_server_aware: Option<bool>,
    /// `/SWAPRUN:CD` and `/SWAPRUN:NET`.
    pub swaprun_cd: bool,
    pub swaprun_net: bool,
    /// `/DRIVER`, `/DRIVER:WDM` and `/DRIVER:UPONLY`.
    pub driver: bool,
    pub driver_wdm: bool,
    pub driver_uponly: bool,
    /// `/RELEASE`: write the PE checksum.
    pub release: bool,
    /// `/Brepro`: the COFF timestamp is a hash of the image.
    pub repro: bool,
    /// `/FUNCTIONPADMIN[:N]`: padding before each hot-patchable function.
    pub function_pad_min: FunctionPadding,
    /// `/DEPENDENTLOADFLAG:N`: the load configuration's DependentLoadFlags.
    pub dependent_load_flags: Option<std::num::NonZeroU16>,
    /// Extended DLL characteristics beyond `/CETCOMPAT`: `/CETCOMPATSTRICT`
    /// (0x2), `/CETIPVALIDATIONRELAXED` (0x4), `/CETDYNAMICAPISINPROC` (0x8)
    /// and `/HOTPATCHCOMPATIBLE` (0x80).
    pub ex_dll_characteristics: bald_pe_write_types::characteristics::ExtendedCharacteristics,
    /// `/FORCE:UNRESOLVED`: undefined symbols are warnings and resolve to 0.
    pub force_unresolved: bool,
    /// `/FORCE:MULTIPLE`: duplicate definitions are warnings; the first wins.
    pub force_multiple: bool,
    /// `/FORCE:MULTIPLERES`: duplicate resources are warnings.
    pub force_multiple_res: bool,
    /// `/WHOLEARCHIVE` without a library: every input archive is whole.
    pub whole_archive_all: bool,
    /// `/ORDER:@file`: COMDAT leader names in the order to lay them out.
    pub order: Vec<bstr::BString>,
    /// `/NOIMPLIB`: write no import library.
    pub no_implib: bool,
    /// `/INCLUDEOPTIONAL:sym`: roots that are pulled only from a library.
    pub include_optional: Vec<String>,
    /// `/INCLUDEGLOB:pattern`: root every known symbol the glob matches.
    pub include_glob: Vec<String>,
    /// `/DISCARD-SECTION:name`: input sections dropped by exact name.
    pub discard_sections: BTreeSet<String>,
    /// `/NODBGDIRMERGE`: the debug directory goes in its own `.cvinfo`.
    pub no_dbg_dir_merge: bool,
    /// `/BUILD-ID`: a CodeView record even without a PDB.
    pub build_id: bool,
    /// `/LINKREPROFULLPATHRSP:file`: list the inputs by absolute path.
    pub full_path_rsp: Option<PathBuf>,
}

impl PeArgs {
    pub fn use_lld_mingw(&mut self) {
        self.lld_link = true;
        self.lld_mingw = true;
        self.stdcall.mingw = true;
        self.auto_import.get_or_insert(true);
    }

    /// Auto-import was enabled before discovering whether any reference needs it.
    pub fn eager_auto_import(&self) -> bool {
        self.auto_import == Some(true)
    }

    pub fn forces_coff_input(&self) -> bool {
        self.machine.is_some() || self.lto_cache.is_some() || self.vfs_overlay.is_some()
    }

    pub fn set_ltcg(&mut self, mode: Option<&str>) -> Result<(), String> {
        match mode {
            None | Some("off" | "incremental") => self.msvc_incremental_codegen = mode == Some("incremental"),
            Some("status" | "nostatus") => self.msvc_ltcg_status = mode == Some("status"),
            Some("pginstrument" | "pgi") => self.profile(Ok(Options::new(Mode::Train(Training::NORMAL)))),
            Some("pgoptimize" | "pgo") => self.profile(Ok(Options::new(Mode::Optimize))),
            Some("pgupdate" | "pgu") => self.profile(Ok(Options::new(Mode::Update))),
            Some(other) => return Err(format!("invalid /LTCG option: {other}")),
        }
        self.msvc_ltcg_off = mode == Some("off");
        if self.msvc_ltcg.is_none() {
            self.msvc_c2 = !self.msvc_ltcg_off;
        }
        Ok(())
    }

    fn profile(&mut self, request: MsvcProfile) {
        self.msvc_profile =
            Some(if self.msvc_profile.is_some() { Err("multiple MSVC profiling modes") } else { request });
    }

    pub fn profile_option(&mut self, key: &str, value: Option<&str>) {
        self.profile(Options::parse(key, value));
    }

    /// Return whether the legacy external compiler disables caching.
    pub fn backend_option(&mut self, option: &str, value: &str) -> Result<bool, String> {
        let fallback = value.strip_prefix("pgd-fallback:").filter(|_| option == "--msvc-ltcg");
        let path = PathBuf::from(fallback.unwrap_or(value));
        if !path.is_absolute() {
            return Err(format!("{option} requires an absolute backend path, as {option}=<path>"));
        }
        if fallback.is_some() {
            if self.msvc_pgd_link.replace(path).is_some() {
                return Err("multiple --msvc-ltcg=pgd-fallback options".into());
            }
            return Ok(false);
        }
        if self.msvc_ltcg.replace(path).is_some() {
            return Err("only one MSVC LTCG backend may be specified".into());
        }
        self.msvc_c2 = option != "--msvc-ltcg";
        self.msvc_bc26 = option == "--msvc-c2-bc26";
        Ok(self.msvc_c2 && !self.msvc_bc26)
    }

    pub fn check_msvc_backend(&mut self) -> Result<(), &'static str> {
        if self.msvc_pgd_link.is_some() && (self.msvc_ltcg.is_some() || self.msvc_profile.is_none()) {
            return Err("--msvc-ltcg=pgd-fallback requires automatic profile-guided MSVC LTCG");
        }
        if self.msvc_pgd.is_some() && self.msvc_profile.is_none() {
            return Err("/PGD requires profile-guided MSVC LTCG");
        }
        if let Some(profile) = &self.msvc_profile {
            if self.msvc_ltcg_off {
                return Err("profile-guided MSVC LTCG is incompatible with /LTCG:OFF");
            }
            if self.msvc_ltcg.is_none() || self.msvc_c2 {
                let options = profile.as_ref().map_err(|e| *e)?;
                if let (Some(standalone), Some(inline)) = (&self.msvc_pgd, &options.database)
                    && standalone != inline
                {
                    return Err("conflicting /PGD and inline PGD filenames");
                }
                if !self.lld_link || self.lld_mingw {
                    return Err("profile-guided MSVC LTCG requires the MSVC-style PE driver");
                }
                self.msvc_c2 = true;
                if options.mode.training() {
                    self.directives.push("/defaultlib:pgort.lib".into());
                }
            }
        }
        if self.msvc_ltcg.is_some() && self.msvc_ltcg_off {
            return Err("/LTCG:OFF requires the automatic MSVC per-object compiler");
        }
        if self.msvc_ltcg.is_some() && (!self.lld_link || self.lld_mingw) {
            return Err("MSVC LTCG requires the MSVC-style PE driver");
        }
        Ok(())
    }

    pub fn direct_profile(&self, image: &Path) -> Option<(&Options, PathBuf)> {
        if self.msvc_ltcg.is_some() && !self.msvc_c2 {
            return None;
        }
        let options = self.msvc_profile.as_ref()?.as_ref().ok()?;
        let db = options.database.as_ref().or(self.msvc_pgd.as_ref());
        Some((options, db.cloned().unwrap_or_else(|| coff_output_with_extension(image, "pgd"))))
    }

    /// Like LINK, accept /LTCG:INCREMENTAL during instrumentation but
    /// generate all probes afresh. An explicit IOBJ is still requested.
    pub fn incremental_c2(&self) -> bool {
        self.msvc_incremental_codegen
            && !self.msvc_profile.as_ref().is_some_and(|p| p.as_ref().is_ok_and(|p| p.mode.training()))
    }

    pub fn ltcg_outputs(&self, image: &Path) -> Option<(PathBuf, Option<PathBuf>)> {
        if self.msvc_ltcg_off {
            return None;
        }
        let object = self
            .msvc_ltcg_out
            .clone()
            .or_else(|| self.incremental_c2().then(|| coff_output_with_extension(image, "iobj")))?;
        let database = self.incremental_c2().then(|| {
            let mut path = object.clone();
            if path.extension().is_some_and(|ext| ext.eq_ignore_ascii_case("iobj")) {
                path.set_extension("ipdb");
            } else {
                path.add_extension("ipdb");
            }
            path
        });
        Some((object, database))
    }

    pub fn msvc_weak_defaults(&self, direct_c2: bool) -> bool {
        (self.native_msvc || direct_c2) && !self.force_multiple && self.allow_duplicate_weak.is_none()
    }

    #[inline]
    pub fn ignore_warning(&mut self, code: &str) {
        self.warning_flags |= match code {
            "4037" => 1,
            "4099" => 2,
            "4217" => 16,
            "importeddllmain" => 32,
            code if code.eq_ignore_ascii_case("longsections") => 64,
            _ => 0,
        };
    }
    /// `/IGNORE:importeddllmain`: no warning for a skipped imported `DllMain`.
    #[inline]
    pub fn ignore_imported_dll_main(&self) -> bool {
        self.warning_flags & 32 != 0
    }
    #[inline]
    pub fn ignore_local_imports(&self) -> bool {
        self.warning_flags & 16 != 0
    }
    #[inline]
    pub fn ignore_missing_order(&self) -> bool {
        self.warning_flags & 1 != 0
    }
    #[inline]
    pub fn ignore_missing_debug(&self) -> bool {
        self.warning_flags & 2 != 0
    }
    #[inline]
    pub fn warn_long_sections(&self) -> bool {
        self.lld_link && !self.lld_mingw && !self.debug_dwarf_given && self.warning_flags & 64 == 0
    }
    #[inline]
    pub fn note_section_alignment(&mut self) {
        self.warning_flags |= 4;
    }
    #[inline]
    pub fn section_alignment_given(&self) -> bool {
        self.warning_flags & 4 != 0
    }
    #[inline]
    pub fn note_incremental_ref(&mut self, on: bool) {
        self.warning_flags |= u8::from(on) << 3;
    }
    #[inline]
    pub fn warn_incremental_ref(&self) -> bool {
        self.warning_flags & 8 != 0
    }
    /// lld-link's parseManifestUAC(): `NO`, or `level=` and `uiAccess=`
    /// settings separated by spaces. An unknown setting is the error.
    pub fn set_manifest_uac(&mut self, value: &str) -> Result<(), String> {
        self.uac = ManifestUac::default();
        if value.eq_ignore_ascii_case("no") {
            self.uac.enabled = false;
            return Ok(());
        }
        let mut rest = value;
        loop {
            rest = rest.trim_start();
            if rest.is_empty() {
                return Ok(());
            }
            let (key, tail) = rest.split_at(rest.find('=').map_or(0, |at| at + 1));
            let (setting, next) = tail.split_once(' ').unwrap_or((tail, ""));
            match key.to_ascii_lowercase().as_str() {
                "level=" => self.uac.level = setting.to_owned(),
                "uiaccess=" => self.uac.ui_access = setting.to_owned(),
                _ => return Err(rest.to_owned()),
            }
            rest = next;
        }
    }
}

/// `HeaderArgs::gnu_explicit` bits.
pub mod explicit {
    pub const OS_MAJOR: u8 = 1;
    pub const OS_MINOR: u8 = 2;
    pub const IMAGE_MAJOR: u8 = 4;
    pub const IMAGE_MINOR: u8 = 8;
    pub const SUBSYSTEM_MAJOR: u8 = 16;
    pub const SUBSYSTEM_MINOR: u8 = 32;
    pub const STACK_RESERVE: u8 = 64;
    pub const HEAP_RESERVE: u8 = 128;
}

/// A PE optional header's Subsystem field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Subsystem(pub u16);

impl Subsystem {
    pub const NATIVE: Self = Self(1);
    pub const WINDOWS: Self = Self(2);
    pub const CONSOLE: Self = Self(3);
    pub const POSIX: Self = Self(7);
    pub const WINDOWS_CE: Self = Self(9);

    /// The subsystem a lowercase `/SUBSYSTEM` (or GNU `--subsystem`) name selects.
    pub fn named(name: &str) -> Option<Self> {
        Some(Self(match name {
            "native" => 1,
            "windows" | "gui" => 2,
            "console" => 3,
            "posix" => 7,
            "windowsce" | "wince" => 9,
            "efi_application" => 10,
            "efi_boot_service_driver" => 11,
            "efi_runtime_driver" => 12,
            "efi_rom" => 13,
            "xbox" => 14,
            "boot_application" => 16,
            _ => return None,
        }))
    }
}
