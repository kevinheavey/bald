//! What the parser does after the last word, up to the options of the link.
//! [`finish`] and [`settle`] have the order of the steps. [`Rest`] does what
//! needs files, belongs to scripts or other formats, or only reports.
//! It gets the whole state only for what a GNU ELF command without a script
//! never needs, and otherwise the parts that it may change.
use anyhow::{Error, Result};
use bald_args_build_elf::{ElfBuildStates, build_elf_args};
use bald_args_build_id::{Selection, StyleError};
use bald_args_common::{
    CommonArgs, EntryPoint, GcReport, IgnoredArgs, Input, NamedFilePosition, side_output::SideOutput,
};
use bald_args_elf::{BuildId, ElfArgs, OutputKind};
use bald_args_elf_formats::Memtag;
use bald_args_macho::MachoArgs;
use bald_args_pe::PeArgs;
use bald_args_plain::finish::{common_args, require_entry};
use bald_args_state::{
    CommonState, ElfDynamicState, ElfLinkState, IcfRequest, InputState, OptimizationState, ParseState,
};
use bald_input_script::CliScriptOrder;
use bald_script_sections::Sections;
use bald_version_script::{CheckedText, VersionScript};
use std::path::{Path, PathBuf};

/// The files that a command names for its results.
pub struct Outputs {
    pub image: PathBuf,
    pub map: Option<PathBuf>,
    pub dependencies: Option<PathBuf>,
    pub reproduce: Option<PathBuf>,
    pub gc_report: GcReport,
}

/// The files that are named after others.
pub struct Derived {
    pub time_trace: Option<PathBuf>,
    pub debug_file: Option<PathBuf>,
}

/// The options of the link.
pub struct Finished<'arg> {
    pub relink_ignored_args: IgnoredArgs<'arg>,
    pub common: CommonArgs<'arg>,
    pub macho: MachoArgs,
    pub pe: PeArgs,
    pub elf: ElfArgs,
}

pub trait Rest<'arg> {
    // For other commands.
    fn thumb(&mut self, common: &mut CommonArgs<'arg>);
    fn formats(&mut self, state: &mut ParseState<'arg>) -> Result<()>;
    fn lld(&mut self, state: &mut ParseState<'arg>) -> Result<()>;
    fn startup(&mut self, state: &mut ParseState<'arg>);
    fn bare_metal(&mut self, state: &mut ParseState<'arg>);
    /// Join the scripts and the definitions of `--defsym`.
    fn scripts(&mut self, state: &mut ParseState<'arg>) -> Result<()>;
    /// What a script needs after the warnings.
    fn arrange(&mut self, state: &mut ParseState<'arg>) -> Result<()>;
    fn output_format(&mut self, state: &mut ParseState<'arg>) -> Result<()>;
    fn script_entry(&mut self, state: &mut ParseState<'arg>);
    fn fragment(&mut self, elf: &mut ElfArgs) -> Result<()>;
    fn safe_thunks(&mut self, macho: &mut MachoArgs) -> Result<()>;

    // For all commands. These only look.
    fn mode_error(&mut self, state: &ParseState<'arg>, why: &'static str) -> Error;
    fn check(&mut self, state: &ParseState<'arg>) -> Result<()>;
    fn check_words(&mut self, state: &ParseState<'arg>) -> Result<()>;
    fn check_pages(&mut self, state: &ParseState<'arg>) -> Result<()>;
    fn check_bundle(&mut self, state: &ParseState<'arg>) -> Result<()>;
    fn check_inputs(&mut self, state: &ParseState<'arg>) -> Result<()>;
    fn check_link(&mut self, elf: &ElfArgs) -> Result<()>;
    fn style_error(&mut self, error: StyleError) -> Error;
    /// Whether later links can patch this output, unless the command says it.
    fn incremental(&mut self, state: &ParseState<'arg>) -> Option<bool>;
    /// Whether the entry point is a number.
    fn address(&mut self, entry: &EntryPoint) -> bool;
    /// Whether the script replaces the default one.
    fn replaces(&mut self, sections: &Sections) -> bool;
    fn position(&mut self, input: &InputState<'arg>) -> NamedFilePosition;

    // For all commands. These change what they get.
    fn warnings(
        &mut self,
        ignored_style: bool,
        common: &CommonState<'arg>,
        ignored_z: &mut Vec<String>,
        script: &mut Vec<String>,
        memtag: &mut Memtag,
    ) -> Result<()>;
    fn definitions(&mut self, order: &mut Option<Box<CliScriptOrder>>, values: &[(String, u64)]);
    fn static_inputs(&mut self, inputs: &mut Vec<Input<'arg>>);
    fn version_script(&mut self, texts: Vec<CheckedText>, lld: bool) -> Result<VersionScript>;
    fn default_version(&mut self, script: Option<VersionScript>, common: &CommonArgs<'arg>, lld: bool)
    -> VersionScript;
    fn input_paths(&mut self, input: &mut InputState<'arg>, link: &ElfLinkState, macho: &MachoArgs, lld: bool);
    fn outputs(
        &mut self,
        outputs: Outputs,
        root: Option<PathBuf>,
        repro: bool,
        time_trace: SideOutput,
        debug_file: SideOutput,
    ) -> (Outputs, Derived);
    fn map_file(&mut self, map: PathBuf, image: &Path) -> PathBuf;
    fn pe(
        &mut self,
        pe: &mut PeArgs,
        common: &CommonState<'arg>,
        link: &ElfLinkState,
        dynamic: &ElfDynamicState,
        optimization: &OptimizationState,
    ) -> Result<()>;
    fn out_implib(&mut self, pe: &PeArgs) -> Option<PathBuf>;
}

/// The command takes only GNU ld's options for ELF (`gnu`), at least none for
/// PE or Mach-O (`elf`), or GNU ld's options for PE (`pe`).
#[derive(Clone, Copy)]
pub struct Grammar {
    pub gnu: bool,
    pub elf: bool,
    pub pe: bool,
}

/// All steps from the last word to the options of the link.
pub fn finish<'arg, R: Rest<'arg>>(
    mut state: ParseState<'arg>,
    grammar: Grammar,
    rest: &mut R,
) -> Result<Finished<'arg>> {
    begin(&mut state, grammar, rest)?;
    let left_shared_mode = state.common.mode.saw_shared() && !state.common.mode.shared();
    patchable(&mut state, rest);
    let (build_id, derived) = settle(&mut state, rest)?;
    name_map(&mut state, rest);
    enter(&mut state, grammar, rest);
    let output_kind = match state.common.mode.resolve(state.macho.uses_macho_options()) {
        Ok(kind) => kind,
        Err(why) => return Err(rest.mode_error(&state, why)),
    };
    state.optimization.opt_level = Some(state.macho.optimize);
    rest.pe(&mut state.pe, &state.common, &state.elf_link, &state.elf_dynamic, &state.optimization)?;
    build(state, grammar, rest, (output_kind, left_shared_mode), build_id, derived)
}

fn begin<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, grammar: Grammar, rest: &mut R) -> Result<()> {
    thumb(state, rest);
    formats(state, grammar, rest)?;
    rest.check(state)?;
    if state.common.mode.lld() { rest.lld(state) } else { Ok(()) }
}

/// GNU ld's ARM emulation applies --thumb-entry last, over -e and ENTRY.
fn thumb<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) {
    if state.common.args.thumb_entry.is_some() {
        rest.thumb(&mut state.common.args);
    }
}

fn formats<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, grammar: Grammar, rest: &mut R) -> Result<()> {
    if grammar.gnu { Ok(()) } else { rest.formats(state) }
}

fn patchable<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) {
    if let Some(on) = rest.incremental(state) {
        state.elf_link.args.incremental = on;
    }
}

fn name_map<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) {
    if state.common.mode.lld() || state.macho.ld64_syntax {
        return;
    }
    if let Some(map) = state.common.args.map_file.take() {
        state.common.args.map_file = Some(rest.map_file(map, &state.common.args.output));
    }
}

/// Add GNU ld's entry point to the undefined names.
fn enter<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, grammar: Grammar, rest: &mut R) {
    if !grammar.elf || state.common.mode.lld() {
        return;
    }
    let address = state.common.args.entry.explicit() && rest.address(&state.common.args.entry);
    let replaced = replaced(state, rest);
    require_entry(&state.common, &mut state.elf_dynamic, address, replaced);
}

fn replaced<'arg, R: Rest<'arg>>(state: &ParseState<'arg>, rest: &mut R) -> bool {
    match &state.script.script_sections {
        Some(sections) => rest.replaces(sections),
        None => false,
    }
}

fn build<'arg, R: Rest<'arg>>(
    state: ParseState<'arg>,
    grammar: Grammar,
    rest: &mut R,
    kind: (OutputKind, bool),
    build_id: Option<BuildId>,
    derived: Derived,
) -> Result<Finished<'arg>> {
    let lld = state.common.mode.lld();
    let no_standard_libraries = state.common.information.no_standard_libraries;
    let standard_library_dirs = !no_standard_libraries && !lld && !grammar.pe;
    let aux_hash = state.common.aux_hash;
    let (icf, threads) = (state.common.icf.mode(), state.common.threads.workers());
    let files = (state.input.inputs, state.input.lib_dirs);
    let names = (state.common.args.output.clone(), derived.time_trace);
    let common = common_args(state.common.args, &state.common.mode, &state.elf_link.z, files, names, icf, threads);
    let states = ElfBuildStates {
        lld,
        build_id,
        elf_layout: state.elf_layout,
        elf_link: state.elf_link,
        elf_dynamic: state.elf_dynamic,
        diagnostics: state.diagnostics,
        script: state.script,
        optimization: state.optimization,
    };
    let mut elf = build_elf_args(
        states,
        kind,
        derived.debug_file,
        aux_hash,
        (standard_library_dirs, no_standard_libraries),
        state.input.link_static,
        state.input.as_needed,
    )?;
    elf.linking.lld_bracket_error = state.input.groups.lld_error();
    elf.linking.lld_options = state.input.lld_options;
    complete(&mut elf, &state.pe, rest)?;
    Ok(Finished { relink_ignored_args: state.relink_ignored_args, common, macho: state.macho, pe: state.pe, elf })
}

fn complete<'arg, R: Rest<'arg>>(elf: &mut ElfArgs, pe: &PeArgs, rest: &mut R) -> Result<()> {
    if elf.layout.section_ordering_script.is_some() {
        rest.fragment(elf)?;
    }
    rest.check_link(elf)?;
    if elf.linking.cmse_implib || !elf.linking.ld_lld {
        elf.linking.out_implib = rest.out_implib(pe);
    }
    Ok(())
}

/// Settle what the words left open. The result has the build ID and the files
/// that are named after others.
fn settle<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) -> Result<(Option<BuildId>, Derived)> {
    let lld = state.common.mode.lld();
    let relocatable = state.common.mode.relocatable();
    state.diagnostics.args.print_map = state.common.print_map;
    state.diagnostics.args.trace_symbols = std::mem::take(&mut state.elf_link.reports.traced);
    rest.check_words(state)?;
    let selection = std::mem::take(&mut state.elf_layout.build_id);
    let ignored_style = matches!(selection, Selection::IgnoredStyle);
    let build_id = match selection.resolve() {
        Ok(id) => id,
        Err(error) => return Err(rest.style_error(error)),
    };
    start(state, rest);
    name_image(state);
    power_base(state, lld, relocatable);
    bare_metal(state, lld, relocatable, rest);
    define(state, lld, rest)?;
    rest.warnings(
        ignored_style,
        &state.common,
        &mut state.elf_link.ignored_z,
        &mut state.script.warnings,
        &mut state.optimization.args.memtag,
    )?;
    arrange(state, lld, rest)?;
    rest.check_pages(state)?;
    format(state, lld, rest)?;
    static_inputs(state, relocatable, rest);
    frame_header(state, rest);
    safe_thunks(state, rest)?;
    rest.check_bundle(state)?;
    script_entry(state, rest);
    versions(state, lld, rest)?;
    rest.check_inputs(state)?;
    rest.input_paths(&mut state.input, &state.elf_link, &state.macho, lld);
    let derived = name_outputs(state, rest);
    Ok((build_id, derived))
}

fn start<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) {
    if state.script.startup_file.is_some() {
        rest.startup(state);
    }
}

fn name_image(state: &mut ParseState<'_>) {
    if state.common.args.output_explicit {
        return;
    }
    if let Some(output) = state.script.output_from_script.take() {
        state.common.args.output = output;
        state.common.args.output_explicit = true;
    }
}

/// The address of a program for PowerPC, which has 32 bits.
fn power_base(state: &mut ParseState<'_>, lld: bool, relocatable: bool) {
    if !state.common.generic_ppc || lld || relocatable {
        return;
    }
    if state.common.mode.shared() || state.common.mode.pie() || state.common.args.image_base.is_some() {
        return;
    }
    state.common.args.image_base = Some(0x0180_0000);
}

/// GNU's bare-metal emulation defaults (TARGET2 as REL32, ...) are not LLD's.
fn bare_metal<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, lld: bool, relocatable: bool, rest: &mut R) {
    if lld {
        state.optimization.args.arm.bare_metal = false;
    } else if state.optimization.args.arm.bare_metal && !relocatable && state.script.script_sections.is_none() {
        rest.bare_metal(state);
    }
}

/// Whether a script holds the definitions of `--defsym`. The parser notes their
/// order when one of them is no number.
fn scripted(state: &ParseState<'_>, lld: bool) -> bool {
    lld || state.script.script_sections.is_some()
        || !state.elf_dynamic.defsym_exprs.is_empty()
        || !state.elf_dynamic.args.defsym_aliases.is_empty()
        || !state.elf_dynamic.defsym_order.is_empty()
}

fn define<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, lld: bool, rest: &mut R) -> Result<()> {
    if scripted(state, lld) {
        return rest.scripts(state);
    }
    let dynamic = &mut state.elf_dynamic;
    rest.definitions(&mut dynamic.cli_script_order, &dynamic.args.defsyms);
    dynamic.defsyms_before_script = None;
    state.script.defsyms_only = false;
    Ok(())
}

fn arrange<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, lld: bool, rest: &mut R) -> Result<()> {
    if state.script.script_sections.is_some() {
        return rest.arrange(state);
    }
    if !lld {
        state.script.literal_input_mode = Some(rest.position(&state.input));
    }
    Ok(())
}

/// Whether a script can choose the format of the output.
fn formatted(state: &ParseState<'_>) -> bool {
    state.script.script_sections.is_some()
        || state.script.search_dirs.1
        || !state.script.script_targets.is_empty()
        || !state.script.format_events.is_empty()
}

fn format<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, lld: bool, rest: &mut R) -> Result<()> {
    if formatted(state) {
        rest.output_format(state)?;
    } else if !state.optimization.args.oformat_explicit {
        state.optimization.args.oformat = None;
    }
    if state.optimization.args.oformat.is_some() {
        raw(state, lld);
    } else if !lld {
        target(state);
    }
    Ok(())
}

/// GNU's CLI target replaces the script target for every ELF link.
fn target(state: &mut ParseState<'_>) {
    if let Some(format) = &state.common.information.output_format {
        let format = format.clone();
        state.script.script_targets.clear();
        state.script.script_targets.push(format);
    }
}

/// A replacing script controls .eh_frame_hdr placement, as in GNU ld.
fn frame_header<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) {
    if state.elf_layout.eh_frame_hdr_explicit {
        return;
    }
    if state.optimization.args.oformat.is_some() || replaced(state, rest) {
        state.elf_layout.args.eh_frame_hdr = false;
    }
}

fn static_inputs<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, relocatable: bool, rest: &mut R) {
    if relocatable {
        rest.static_inputs(&mut state.input.inputs);
    }
}

fn safe_thunks<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) -> Result<()> {
    if matches!(state.common.icf, IcfRequest::SafeThunks) { rest.safe_thunks(&mut state.macho) } else { Ok(()) }
}

fn script_entry<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) {
    if state.script.script_sections.is_some() || state.script.script_entry.is_some() {
        rest.script_entry(state);
    }
}

fn versions<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, lld: bool, rest: &mut R) -> Result<()> {
    if !state.elf_dynamic.version_text.is_empty() {
        let texts = std::mem::take(&mut state.elf_dynamic.version_text);
        state.elf_dynamic.args.version_script = Some(rest.version_script(texts, lld)?);
    }
    if state.elf_link.default_symver {
        let script = state.elf_dynamic.args.version_script.take();
        state.elf_dynamic.args.version_script = Some(rest.default_version(script, &state.common.args, lld));
    }
    Ok(())
}

/// A raw image has no loader: -pie and -shared cannot apply (gold PR 21518),
/// so keep the requested address origin while suppressing ELF-only tables such
/// as .interp and .dynamic.
fn raw(state: &mut ParseState<'_>, lld: bool) {
    if !lld {
        state.elf_layout.args.gc_sections = false;
    }
    if (state.common.mode.shared() || state.common.mode.pie()) && state.common.args.image_base.is_none() {
        state.common.args.image_base = Some(0);
    }
    state.common.mode.suppress_dynamic();
    state.elf_layout.static_mode = true;
    state.elf_layout.args.dynamic_linker.clear();
    state.elf_layout.args.dynamic_linker_given = false;
    state.elf_layout.args.eh_frame_hdr = false;
}

fn name_outputs<'arg, R: Rest<'arg>>(state: &mut ParseState<'arg>, rest: &mut R) -> Derived {
    let time_trace = std::mem::take(&mut state.common.time_trace);
    let debug_file = std::mem::take(&mut state.diagnostics.separate_debug_file);
    let args = &mut state.common.args;
    let outputs = Outputs {
        image: std::mem::take(&mut args.output),
        map: args.map_file.take(),
        dependencies: args.dependency_file.take(),
        reproduce: args.reproduce.take(),
        gc_report: std::mem::take(&mut state.elf_link.args.gc_report),
    };
    let (outputs, derived) = rest.outputs(outputs, args.chroot.clone(), state.common.repro, time_trace, debug_file);
    args.output = outputs.image;
    args.map_file = outputs.map;
    args.dependency_file = outputs.dependencies;
    args.reproduce = outputs.reproduce;
    state.elf_link.args.gc_report = outputs.gc_report;
    derived
}
