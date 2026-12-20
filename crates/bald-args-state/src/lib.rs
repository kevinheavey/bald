use bald_args_common::{IcfArg, Input, InputKind};
use bald_args_elf::ZFlags;
use bald_args_macho::MachoArgs;
use bald_args_pe::PeArgs;
use bald_layout_control::{InvalidSectionAddress, ShortSection};
use std::path::PathBuf;
mod information;
pub mod operand;
pub mod ordering;
pub mod pe_sizes;

/// GCC's wrapper is an ignored plugin argument in ld.lld mode, including
/// when a MinGW GCC driver supplies the native Windows executable name.
pub fn is_gcc_lto_wrapper(option: &str) -> bool {
    option.ends_with("lto-wrapper")
        || option.rsplit(['/', '\\']).next().is_some_and(|name| name.eq_ignore_ascii_case("lto-wrapper.exe"))
}

pub enum ParseAction {
    Unrecognized,
    Handled,
    Print(PrintRequest),
}
pub enum PrintRequest {
    Help,
    DetailedHelp,
    Version,
    TargetHelp,
    OutputFormat,
    Sysroot(PathBuf),
}

/// Action for -v and -V once all inputs are known.
pub enum ShortVersion {
    Silent,
    Stderr,
    Stop,
    Continue,
}

impl ShortVersion {
    pub fn select(requested: bool, ld64: bool, elf_lld: bool, inputs: &[Input<'_>]) -> Self {
        if !requested {
            return Self::Silent;
        }
        if ld64 {
            return Self::Stderr;
        }
        // In ELF LLD mode a library alone does not keep the link running.
        if elf_lld {
            return if inputs.iter().any(|input| input.direct) { Self::Continue } else { Self::Stop };
        }
        if inputs.is_empty() { Self::Stop } else { Self::Continue }
    }
}

/// Retain the spelling used by the driver and the start of its joined operand.
/// A deferred diagnostic owns the argument only when parsing the limit failed.
pub struct CoffLimit<T> {
    arg: T,
    start: usize,
}
impl<'a> CoffLimit<&'a str> {
    pub fn parse(arg: &'a str) -> Option<Self> {
        let name = arg.strip_prefix(['/', '-'])?;
        let name = name.strip_prefix('?').unwrap_or(name);
        let key = "errorlimit:";
        name.get(..key.len())?
            .eq_ignore_ascii_case(key)
            .then_some(Self { arg, start: arg.len() - name.len() + key.len() })
    }

    pub fn into_owned(self) -> CoffLimit<Box<str>> {
        CoffLimit { arg: self.arg.into(), start: self.start }
    }
}
impl<T: AsRef<str>> CoffLimit<T> {
    pub fn parts(&self) -> (&str, &str) {
        let arg = self.arg.as_ref();
        (&arg[..self.start - 1], &arg[self.start..])
    }
}

#[derive(Default)]
pub struct ParseState<'arg> {
    pub relink_ignored_args: bald_args_common::IgnoredArgs<'arg>,
    pub input: InputState<'arg>,
    pub common: CommonState<'arg>,
    pub elf_layout: ElfLayoutState,
    pub elf_link: ElfLinkState,
    pub elf_dynamic: ElfDynamicState,
    pub diagnostics: DiagnosticsState,
    pub macho: MachoArgs,
    pub script: ScriptState,
    pub pe: PeArgs,
    pub pe_entry: bald_args_pe::entry::Request,
    pub pe_size_errors: pe_sizes::SizeErrors,
    pub last_wins: bald_args_last_wins::Deferred,
    pub coff_limit_error: Option<CoffLimit<Box<str>>>,
    pub optimization: OptimizationState,
    pub input_stack: Vec<SavedInputState>,
}
#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(PartialEq, Eq))]
pub struct SavedInputState {
    as_needed: bool,
    copy_needed: bool,
    whole_archive: bool,
    link_static: bool,
}
pub struct InputScope<'state, 'arg> {
    input: &'state mut InputState<'arg>,
    stack: &'state mut Vec<SavedInputState>,
}
impl<'state, 'arg> InputScope<'state, 'arg> {
    pub fn new(input: &'state mut InputState<'arg>, stack: &'state mut Vec<SavedInputState>) -> Self {
        Self { input, stack }
    }
    pub fn push_state(&mut self) {
        self.input.push_state(self.stack);
    }
    pub fn pop_state(&mut self) -> bool {
        self.input.pop_state(self.stack)
    }
    pub fn set_as_needed<const ENABLED: bool>(&mut self) {
        self.input.as_needed = ENABLED;
    }
    pub fn set_whole_archive<const ENABLED: bool>(&mut self) {
        self.input.whole_archive = ENABLED;
    }
    pub fn bracket(&mut self, bracket: bald_args_brackets::Bracket) -> Result<(), &'static str> {
        self.input.groups.advance(bracket)
    }
}
#[derive(Default)]
pub struct InputState<'arg> {
    pub native_argv: bald_native_argv::Parse,
    pub inputs: Vec<Input<'arg>>,
    pub lib_dirs: Vec<PathBuf>,
    pub as_needed: bool,
    pub copy_needed: bool,
    pub whole_archive: bool,
    pub link_static: bool,
    pub binary_format: bool,
    pub groups: bald_args_brackets::InputGroups,
    /// A GNU failure with an LLD-only option suggests running as ld.lld.
    pub lld_options: bool,
    /// Last -Y [P,]DIRS default list, searched after -L.
    pub default_dirlist: Option<String>,
}
impl<'arg> InputState<'arg> {
    fn push_state(&self, stack: &mut Vec<SavedInputState>) {
        stack.push(SavedInputState {
            as_needed: self.as_needed,
            copy_needed: self.copy_needed,
            whole_archive: self.whole_archive,
            link_static: self.link_static,
        });
    }
    fn pop_state(&mut self, stack: &mut Vec<SavedInputState>) -> bool {
        let Some(saved) = stack.pop() else {
            return false;
        };
        self.as_needed = saved.as_needed;
        self.copy_needed = saved.copy_needed;
        self.whole_archive = saved.whole_archive;
        self.link_static = saved.link_static;
        true
    }
    pub fn group(&self) -> u32 {
        self.groups.group()
    }
    pub fn finish_default_dirlist(&mut self) {
        if let Some(list) = self.default_dirlist.take() {
            let list = list.strip_prefix("P,").unwrap_or(&list);
            let dirs = list.split(':').filter(|dir| !dir.is_empty());
            self.lib_dirs.extend(dirs.map(PathBuf::from));
        }
    }
    pub fn named_file_position(&self, index: usize) -> bald_args_common::NamedFilePosition {
        bald_args_common::NamedFilePosition {
            index,
            as_needed: self.as_needed,
            whole_archive: self.whole_archive,
            lazy: self.groups.lazy(),
            binary: self.binary_format,
            link_static: self.link_static,
        }
    }
    #[inline]
    pub fn input<const DIRECT: bool>(&self, kind: InputKind<'arg>) -> Input<'arg> {
        Input {
            kind,
            direct: DIRECT,
            script_applied: false,
            as_needed: self.as_needed,
            copy_needed: self.copy_needed,
            weak: false,
            whole_archive: self.whole_archive,
            link_static: self.link_static,
            binary: self.binary_format,
            lazy: self.groups.lazy(),
            group: self.groups.operand_group(),
        }
    }
    #[inline]
    pub fn push_file(&mut self, path: impl Into<std::borrow::Cow<'arg, str>>) {
        self.inputs.push(self.input::<true>(InputKind::File(path.into())));
    }
    pub fn push_transported_file(&mut self, path: &str) -> anyhow::Result<bool> {
        if let Some(path) = self.native_argv.file(path).map_err(anyhow::Error::msg)? {
            self.inputs.push(self.input::<true>(InputKind::NativeFile(path)));
            return Ok(true);
        }
        Ok(false)
    }
    pub fn push(&mut self, kind: InputKind<'arg>) {
        self.inputs.push(self.input::<false>(kind));
    }
}
/// The last ICF request. Mach-O checks the thunk variant against the final architecture.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IcfRequest {
    Mode(IcfArg),
    SafeThunks,
}

impl IcfRequest {
    pub fn mode(self) -> IcfArg {
        match self {
            Self::Mode(mode) => mode,
            Self::SafeThunks => IcfArg::Safe,
        }
    }
}

pub struct CommonState<'arg> {
    pub args: bald_args_common::CommonArgs<'arg>,
    pub threads: bald_args_threads::Threads,
    pub icf: IcfRequest,
    pub mode: bald_args_output_mode::OutputMode,
    pub aux_hash: u64,
    pub orders: ordering::Orders,
    pub time_trace: bald_args_common::side_output::SideOutput,
    pub repro: bool,
    /// `-v`/`-V`: print the version, then link any inputs named.
    pub print_version: bool,
    /// ld.lld's `--version`/`--help`: answered once the whole command line
    /// has parsed and checked, as lld does.
    pub deferred_print: Option<PrintRequest>,
    pub llvm_grammar: bool,
    pub cross_driver_options: bool,
    pub gold_or_mold: bool,
    pub gold: bool,
    pub generic_ppc: bool,
    pub information: bald_args_gnu_defaults::Information,
    /// The last applied `-Map` named nothing; GNU ld warns once options settle.
    pub empty_map_file: bool,
}
impl CommonState<'_> {
    /// GNU uses the last map destination; LLD gives -M precedence.
    pub fn select_map_file(&mut self, reports: &mut DiagnosticsState, value: &str) {
        if !self.mode.lld() || !reports.args.print_map {
            self.args.map_file = (!value.is_empty()).then(|| value.into());
            self.empty_map_file = value.is_empty();
            reports.args.print_map = false;
        }
    }
}
pub struct ElfLayoutState {
    pub args: bald_args_elf::LayoutArgs,
    pub static_mode: bool,
    pub build_id: bald_args_build_id::Selection,
    pub lld_nmagic: bool,
    /// Whether `--[no-]eh-frame-hdr` was given.
    pub eh_frame_hdr_explicit: bool,
    pub named_address_error: Option<anyhow::Error>,
    /// LLD validates only the last short address for each section.
    short_address_errors: Option<Box<[Option<InvalidSectionAddress>; 3]>>,
}
pub struct ElfLinkState {
    /// Explicit LLD codegen level, checked after all -plugin-opt=O aliases.
    pub lto_cgo: Option<u8>,
    pub args: bald_args_elf::LinkingArgs,
    pub ignored_z: Vec<String>,
    pub unresolved_diagnostics: bald_args_unresolved::DiagnosticPolicy,
    pub z: ZOptions,
    pub default_symver: bool,
}
impl ElfLinkState {
    /// `--[no-]incremental`, `/INCREMENTAL[:NO]`: last wins over the default.
    pub fn set_incremental(&mut self, on: bool) {
        self.args.incremental = on;
        self.args.incremental_requested = true;
    }
    /// GNU options belong to the most recently named plugin. ld.lld accepts the compiler driver's plugin selection without loading it.
    pub fn set_plugin(&mut self, path: String, lld: bool) {
        if lld {
            return;
        }
        if let Some(previous) = self.args.plugin.replace(path) {
            self.args.plugins.push((previous, std::mem::take(&mut self.args.plugin_opts)));
        }
    }
    pub fn push_plugin_option(&mut self, option: String, lld: bool) {
        if lld
            && (is_gcc_lto_wrapper(&option)
                || option.starts_with("-fresolution=")
                || option.starts_with("-pass-through="))
        {
            return;
        }
        self.args.plugin_opts.push(option);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DefsymKind {
    Absolute,
    Alias,
    Expression,
}

impl ParseState<'_> {
    pub fn finish_map_file(&mut self) {
        if !self.common.mode.lld()
            && !self.macho.ld64_syntax
            && let Some(path) = &mut self.common.args.map_file
        {
            *path = bald_args_gnu_defaults::map_path(path, &self.common.args.output);
            if !path.is_dir() {
                return;
            }
            let mut name = self.common.args.output.file_name().unwrap_or_default().to_os_string();
            name.push(".map");
            path.push(name);
        }
    }

    /// Select ld.lld defaults and its -L directories collected before -T scripts.
    pub fn set_lld(&mut self, lld: bool, lib_dirs: Vec<PathBuf>) {
        self.common.mode = bald_args_output_mode::OutputMode::new(lld);
        self.input.groups = bald_args_brackets::InputGroups::new(lld);
        self.input.lib_dirs = lib_dirs;
        // Every personality defaults to GNU ld's `-z nostart-stop-gc`, not
        // ld.lld 13+'s `-z start-stop-gc`: a `__start_`/`__stop_` reference
        // keeps the whole array it brackets (gold PR 31415). An explicit
        // `-z start-stop-gc` is still honoured.
        self.elf_link.z.flags.symbols.start_stop_gc = false;
        // ld.lld 16 and later default to --no-undefined-version.
        self.elf_dynamic.args.no_undefined_version = lld;
        // ld.lld reports ordering-file names it cannot place unless told not to.
        self.elf_layout.args.warn_symbol_ordering = lld;
        self.optimization.args.call_graph_profile_sort = if lld {
            bald_call_graph_types::CallGraphProfileSort::Cdsort
        } else {
            bald_call_graph_types::CallGraphProfileSort::Hfsort
        };
        // ld.lld uses -z execstack for stack permissions; its RWX warning defaults off.
        self.elf_link.z.execstack = lld.then_some(false);
        self.diagnostics.args.warn_execstack = true;
        self.diagnostics.args.warn_rwx_segments = !lld;
        // ld.lld relaxes to gp only under an explicit --relax-gp.
        self.optimization.args.relax_gp = !lld;
        self.optimization.args.arm.fix_arm1176 = !lld;
        self.optimization.args.arm.fix_cortex_a8 = lld.then_some(false);
        // ld never threads branches; ld.lld does from -O2 unless told not to.
        self.optimization.branch_to_branch = (!lld).then_some(false);
    }

    pub fn finish_options(&mut self) -> Result<(), &'static str> {
        self.macho.finish_syslibroots();
        if self.macho.ld64_syntax || self.macho.output_option.is_some() {
            if self.common.mode.pie() && self.common.mode.relocatable() {
                return Err("-r and -pie may not be used together");
            }
        } else {
            self.common.mode.check_shared_pie(false)?;
        }
        self.input.finish_default_dirlist();
        self.optimization.args.gold = self.common.gold;
        if self.common.mode.relocatable() {
            if self.common.mode.lld() {
                if !self.common.gold_or_mold || self.common.gold {
                    self.common
                        .icf
                        .mode()
                        .check_partial(!self.common.gold_or_mold && self.diagnostics.args.gdb_index)?;
                }
                // LLD's checkOptions refuses -r with --export-dynamic too.
                if self.elf_link.args.export_dynamic && !self.macho.ld64_syntax && !self.common.gold_or_mold {
                    return Err("-r and --export-dynamic may not be used together");
                }
                (self.common.args.strip_all, self.common.args.strip_debug) = (false, false);
            }
            self.diagnostics.args.gdb_index = false;
        }
        Ok(())
    }
}

impl ElfLayoutState {
    pub fn set_short_section_start(
        &mut self,
        section: ShortSection,
        address: Result<u64, InvalidSectionAddress>,
        lld: bool,
    ) -> Result<(), InvalidSectionAddress> {
        let index = section as usize;
        let address = match address {
            Ok(value) => value,
            Err(error) if lld => {
                self.short_address_errors.get_or_insert_with(Default::default)[index] = Some(error);
                return Ok(());
            }
            Err(error) => return Err(error),
        };
        if let Some(errors) = &mut self.short_address_errors {
            errors[index] = None;
        }
        self.args.control.short_segment_starts[index] = Some(address);
        self.store_section_start((section.name().into(), address));
        Ok(())
    }

    pub fn check_short_section_starts(&mut self) -> Result<(), InvalidSectionAddress> {
        self.short_address_errors.take().and_then(|errors| (*errors).into_iter().flatten().next()).map_or(Ok(()), Err)
    }

    pub fn set_section_start(&mut self, request: (String, u64), lld: bool) {
        if lld
            && let Some(section) = ShortSection::from_name(&request.0)
            && self.args.control.short_segment_starts[section as usize].is_some()
        {
            return;
        }
        self.store_section_start(request);
    }

    fn store_section_start(&mut self, request: (String, u64)) {
        if let Some(existing) = self.args.section_start.iter_mut().find(|(name, _)| *name == request.0) {
            existing.1 = request.1;
        } else {
            self.args.section_start.push(request);
        }
    }
}

impl ElfDynamicState {
    /// `--filter`/`-F`: GNU ld keeps the last name, ld.lld every one.
    pub fn push_filter(&mut self, name: &str, lld: bool) {
        if !lld {
            self.args.filter.clear();
        }
        self.args.filter.push(name.to_string());
    }
}

#[derive(Default)]
pub struct ElfDynamicState {
    pub args: bald_args_elf::DynamicArgs,
    pub version_text: Vec<bald_version_script::CheckedText>,
    pub dynamic_list_explicit: bool,
    /// `--defsym name=expr` with any other expression: (name, expr text),
    /// assignments the link's script evaluates.
    pub defsym_exprs: Vec<(String, String)>,
    /// Argument order across the three storage paths. Empty for the ordinary
    /// all-numeric case, whose injection loop already applies last-wins order.
    pub defsym_order: Vec<(DefsymKind, usize)>,
    pub cli_script_order: Option<Box<bald_input_script::CliScriptOrder>>,
    /// How many `defsyms`, `defsym_aliases` and `defsym_exprs` came before
    /// the last `-T` script: a script assignment beats those and loses to
    /// the rest, as GNU ld and lld assign them in command-line order.
    pub defsyms_before_script: Option<[usize; 3]>,
}

pub struct DiagnosticsState {
    pub args: bald_args_elf::DiagnosticsArgs,
    pub separate_debug_file: bald_args_common::side_output::SideOutput,
}

pub struct DefaultScript {
    pub path: String,
    /// Earlier LLD occurrences still need to be readable.
    pub superseded: Vec<String>,
}

#[derive(Default)]
pub struct ScriptState {
    /// Replayed explicit scripts known not to open any INPUT/GROUP files.
    pub no_input_scripts: usize,
    pub file_remap: Option<bald_args_elf::InputRemap>,
    pub default_script: Option<DefaultScript>,
    pub explicit_script: bool,
    pub script_sections: Option<bald_script_sections::Sections>,
    pub script_targets: Vec<String>,
    pub target_output: Option<(usize, bool)>,
    pub format_events: Vec<bald_script_types::OutputFormatEvent>,
    pub input_format_events: Vec<(usize, bool)>,
    pub script_output_arch: Option<String>,
    pub startup_file: Option<PathBuf>,
    pub output_from_script: Option<PathBuf>,
    pub script_entry: Option<bald_script_name::Name>,
    pub linker_version: bool,
    pub force_group_allocation: bool,
    pub literal_input_mode: Option<bald_args_common::NamedFilePosition>,
    pub script_position: Option<usize>,
    pub script_group: u32,
    /// `script_sections` holds only `--defsym` expressions, no `-T` script.
    pub defsyms_only: bool,
    /// INSERT source texts that a subsequent script reparses as its continuation.
    pub insert_text: bald_script_text::replay::InsertScripts,
    pub warnings: Vec<String>,
    /// Script SEARCH_DIRs and whether a script replaced the default directory set.
    pub search_dirs: (Vec<PathBuf>, bool),
}

impl ParseState<'_> {
    /// -e wins over script ENTRY; replacing GNU scripts otherwise prefer start.
    pub fn take_script_entry(&mut self) {
        if self.common.args.entry.explicit() {
            return;
        }
        if let Some(entry) = self.script.script_entry.take() {
            // GNU reads its built-in ENTRY after a command script that only augments the layout.
            if !self.common.mode.lld()
                && !self.script.search_dirs.1
                && self.script.script_sections.as_ref().and_then(|sc| sc.insert()).is_some_and(|i| i.anchor().is_some())
            {
                return;
            }
            self.common.args.entry = bald_args_common::EntryPoint::Script(entry.into_bytes());
        } else if !self.common.mode.lld()
            && (self.script.script_sections.as_ref()).is_some_and(|sc| sc.insert().is_none())
        {
            self.common.args.entry = bald_args_common::EntryPoint::ScriptFallback;
        }
    }

    pub fn finish_output_format(&mut self) -> anyhow::Result<()> {
        use bald_args_elf_formats::RawFormat;
        let targets = &mut self.script.script_targets;
        let mut raw = targets.iter().find_map(|name| RawFormat::from_name(name));
        // GNU ld writes a replacing script's output in the input format last
        // selected (`-b`, a -T script's TARGET) unless OUTPUT_FORMAT names one.
        if !self.common.mode.lld() && self.script.search_dirs.1 && self.input.binary_format {
            raw = Some(RawFormat::Binary);
        }
        targets.retain(|name| RawFormat::from_name(name).is_none());
        // Both frontends take only the first raw/native script OUTPUT_FORMAT.
        let mut first = None;
        for event in &self.script.format_events {
            let keep = bald_script_clause_policy::Repeated::OutputFormat.keep(self.common.mode.lld());
            let _discarded = keep.offer(&mut first, event);
        }
        if let Some(event) = first {
            let big = self.optimization.args.big_endian;
            let text = event.format.selected_text(big).map_err(|error| error.into_anyhow())?;
            raw = RawFormat::from_name(text);
            *targets = match raw {
                Some(_) => Vec::new(),
                None => vec![text.to_owned()],
            };
        }

        if self.common.mode.lld() && raw.is_some_and(|format| format != RawFormat::Binary) {
            anyhow::bail!("unknown output format");
        }
        // GNU --oformat replaces the script; LLD's ELF spelling leaves script binary active.
        if !self.optimization.args.oformat_explicit
            || self.common.mode.lld() && self.optimization.args.oformat.is_none() && raw.is_some()
        {
            self.optimization.args.oformat = raw;
        }
        if self.optimization.args.oformat.is_none() || self.common.mode.lld() {
            return Ok(());
        }
        for sections in self.script.script_sections.iter_mut() {
            sections.edit_commands(|commands| {
                for command in commands {
                    if let bald_script_sections::Command::Output(output) = command {
                        output.raw_contents = output.nonalloc && !output.noload;
                        output.nonalloc = output.noload;
                    }
                }
            });
        }
        Ok(())
    }
}

pub struct OptimizationState {
    pub args: bald_args_elf::OptimizationArgs,
    /// Explicit `--[no-]branch-to-branch`; unset follows lld: on at `-O2`.
    pub branch_to_branch: Option<bool>,
    pub opt_level: Option<u8>,
    pub emulation_error: Option<String>,
}
impl Default for CommonState<'_> {
    fn default() -> Self {
        Self {
            args: bald_args_common::CommonArgs {
                output: PathBuf::from("a.out"),
                fork: true,
                quick_exit: true,
                time_trace_granularity: 500,
                ..Default::default()
            },
            threads: Default::default(),
            icf: IcfRequest::Mode(IcfArg::None),
            mode: Default::default(),
            aux_hash: 0,
            orders: Default::default(),
            time_trace: Default::default(),
            repro: false,
            print_version: false,
            deferred_print: None,
            llvm_grammar: false,
            cross_driver_options: true,
            gold_or_mold: false,
            gold: false,
            generic_ppc: false,
            information: Default::default(),
            empty_map_file: false,
        }
    }
}
impl Default for ElfLayoutState {
    fn default() -> Self {
        Self {
            args: bald_args_elf::LayoutArgs {
                dynamic_linker: String::from("/lib64/ld-linux-x86-64.so.2"),
                rosegment: true,
                ..Default::default()
            },
            static_mode: false,
            build_id: Default::default(),
            lld_nmagic: false,
            eh_frame_hdr_explicit: false,
            named_address_error: None,
            short_address_errors: None,
        }
    }
}
impl Default for ElfLinkState {
    fn default() -> Self {
        Self {
            lto_cgo: None,
            args: bald_args_elf::LinkingArgs { dependent_libraries: true, gnu_unique: true, ..Default::default() },
            ignored_z: Vec::new(),
            unresolved_diagnostics: Default::default(),
            z: ZOptions::default(),
            default_symver: false,
        }
    }
}
impl Default for DiagnosticsState {
    fn default() -> Self {
        Self {
            args: bald_args_elf::DiagnosticsArgs {
                warn_execstack: true,
                warn_rwx_segments: true,
                error_limit: 20,
                ..Default::default()
            },
            separate_debug_file: Default::default(),
        }
    }
}
impl Default for OptimizationState {
    fn default() -> Self {
        Self {
            args: bald_args_elf::OptimizationArgs {
                relax: true,
                relax_gp: true,
                merge_sections: true,
                arm: bald_args_elf::ArmOptions { merge_exidx: true, fix_arm1176: true, ..Default::default() },
                check_sections: true,
                ..Default::default()
            },
            branch_to_branch: None,
            opt_level: None,
            emulation_error: None,
        }
    }
}

pub struct ZOptions {
    pub execstack: Option<bool>,
    pub relro: bool,
    pub now: bool,
    pub pack_relative_relocs: bool,
    pub packing_format: bald_args_elf_formats::relocation_packing::PackingFormat,
    /// -z mark-plt: PLT tags and JUMP_SLOT addends for glibc rewriting.
    pub mark_plt: bool,
    pub unresolved: bald_args_unresolved::UnresolvedPolicy,
    pub multiple_definitions: bald_args_common::MultipleDefinitions,
    pub max_page_size: Option<u64>,
    pub no_section_headers: bool,
    pub relro_explicit: bool,
    pub keep_text_section_prefix: bool,
    pub separate_code: Option<bald_layout_control::SeparateCode>,
    pub flags: ZFlags,
}

impl Default for ZOptions {
    fn default() -> Self {
        Self {
            execstack: None,
            relro: true,
            now: false,
            pack_relative_relocs: false,
            packing_format: Default::default(),
            mark_plt: false,
            unresolved: bald_args_unresolved::UnresolvedPolicy::default(),
            multiple_definitions: Default::default(),
            max_page_size: None,
            no_section_headers: false,
            relro_explicit: false,
            keep_text_section_prefix: false,
            separate_code: None,
            flags: ZFlags::default(),
        }
    }
}
