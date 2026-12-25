use bald_args_diagnostics::{ColorMode, Diagnostics};
use bald_args_exports::{Export, Reports, Source};
use bald_args_plain::settle::Files;
use bald_args_script::{load_dynamic_list, load_version_script};
use bald_args_state::{CommonState, ElfLinkState, ParseState};
use bald_args_tables::hint::{SECTION_ALIGN, TRADITIONAL_FORMAT};
use bald_args_threads::Threads;
use bald_args_unresolved::DiagnosticPolicy;
use bald_input_script::CliScriptOrder;
use bald_layout_control::ShortSection;
use bald_version_script::{CheckedText, DynamicList};
use std::path::{Path, PathBuf};

/// What an option changes in the link's shared diagnostics.
#[derive(Default)]
struct Effects {
    silence: bool,
    retain_output: bool,
    force_output: bool,
    begin_fatal: bool,
}

/// The frontend, and the state of the link's diagnostics before the option.
struct Context {
    lld: bool,
    ld64: bool,
    silenced: bool,
    warnings_are_errors: bool,
}

fn settle(
    policy: &mut DiagnosticPolicy,
    fatal_warnings: &mut bool,
    no_warnings: &mut bool,
    context: &Context,
    flag: &str,
) -> Option<Effects> {
    let mut effects = Effects::default();
    match flag {
        "--noinhibit-exec" | "--noinhibit_exec" if !context.lld || flag == "--noinhibit-exec" => {
            policy.retain_output();
            effects.retain_output = true;
            effects.force_output = true;
        }
        "-w" | "--no-warnings" => {
            effects.silence = !context.ld64 || !context.warnings_are_errors;
            *no_warnings = effects.silence || context.silenced;
            if !context.lld && !context.ld64 {
                policy.retain_output();
                effects.retain_output = true;
                *fatal_warnings = false; // lexsup.c: -w clears config.fatal_warnings too.
            }
        }
        "--fatal-warnings" => {
            effects.begin_fatal = !context.lld && !*fatal_warnings;
            *fatal_warnings = true;
        }
        "--no-fatal-warnings" => *fatal_warnings = false,
        _ => return None,
    }
    Some(effects)
}

/// Apply canonical diagnostic options. GNU tracks forced output separately from the severity that `bald_args_plain` sets.
pub fn apply(
    common: &mut CommonState<'_>,
    link: &mut ElfLinkState,
    diagnostics: &Diagnostics,
    ld64: bool,
    flag: &str,
) -> bool {
    let context = Context {
        lld: common.mode.lld(),
        ld64,
        silenced: diagnostics.silenced(),
        warnings_are_errors: diagnostics.warnings_are_errors(),
    };
    let args = &mut common.args;
    let policy = &mut link.unresolved_diagnostics;
    let Some(effects) = settle(policy, &mut args.fatal_warnings, &mut args.no_warnings, &context, flag) else {
        return false;
    };
    if effects.silence {
        diagnostics.silence();
    }
    if effects.retain_output {
        diagnostics.allow_recovered_errors();
    }
    if effects.force_output {
        diagnostics.force_output();
    }
    if effects.begin_fatal {
        diagnostics.begin_fatal_warnings();
    }
    true
}

fn settle_reports(asked: Reports, reports: &mut bald_args_elf::DiagnosticsArgs) {
    reports.warn_common = asked.common.unwrap_or(reports.warn_common);
    reports.warn_execstack = asked.stack.unwrap_or(reports.warn_execstack);
    reports.warn_execstack_explicit = asked.stack_explicit.unwrap_or(reports.warn_execstack_explicit);
    reports.error_execstack = asked.stack_error.unwrap_or(reports.error_execstack);
    reports.warn_rwx_segments = asked.writable_code.unwrap_or(reports.warn_rwx_segments);
    reports.warn_rwx_explicit |= asked.writable_code_explicit;
    reports.error_rwx_segments = asked.writable_code_error.unwrap_or(reports.error_rwx_segments);
    reports.gdb_index = asked.gdb_index.unwrap_or(reports.gdb_index);
    reports.debug_names = asked.debug_names.unwrap_or(reports.debug_names);
    reports.no_warn_search_mismatch |= asked.hide_skipped_libraries;
    reports.cref = asked.cross_reference.unwrap_or(reports.cref);
    reports.warn_textrel = asked.text_relocations.or(reports.warn_textrel);
}

/// The files that the options name.
struct Named<'state> {
    root: Option<&'state Path>,
    dirs: &'state [PathBuf],
    read: &'state mut Vec<PathBuf>,
    hash: &'state mut u64,
}

impl Files for Named<'_> {
    type Error = anyhow::Error;

    fn versions(&mut self, source: &Source, text: &mut Vec<CheckedText>) -> anyhow::Result<()> {
        let places = (self.root, &self.dirs[..source.dirs]);
        load_version_script(self.read, places, &source.path, (text, false), self.hash)
    }

    fn names(&mut self, export: &Export, list: &mut Option<DynamicList>) -> anyhow::Result<()> {
        if let Export::List(source) = export {
            let places = (self.root, &self.dirs[..source.dirs]);
            load_dynamic_list(self.read, places, &source.path, list, self.hash, false)?;
        } else {
            bald_args_exports::add(export, list.get_or_insert_with(Default::default))?;
        }
        Ok(())
    }

    fn place(&mut self, order: &mut Option<Box<CliScriptOrder>>, position: usize, numbers: usize) {
        bald_input_script::cli::push(order, position, "", (numbers, true));
    }
}

/// Pass on what the words that `front` read ask of the diagnostics and of the list of exports.
pub fn settle_front(diagnostics: &Diagnostics, state: &mut ParseState<'_>) -> anyhow::Result<()> {
    let mut asked = std::mem::take(&mut state.elf_link.reports);
    // Other handlers can add more names.
    state.elf_link.reports.traced = std::mem::take(&mut asked.traced);
    // A later `-w` does not take these back. GNU ld acts on both without a word, so they are never fatal.
    if asked.section_align {
        diagnostics.warn(format_args!("{SECTION_ALIGN}"));
    }
    if asked.traditional_format {
        diagnostics.warn(format_args!("{TRADITIONAL_FORMAT}"));
    }
    let fatal = diagnostics.keep_names(&asked.kept_names);
    if state.common.args.no_warnings {
        diagnostics.silence();
        diagnostics.allow_recovered_errors();
    }
    if state.common.args.fatal_warnings && !fatal {
        diagnostics.begin_fatal_warnings();
    }
    if let Some(mangled) = asked.mangled_names {
        diagnostics.set_demangle(!mangled);
        state.macho.demangle = !mangled;
    }
    if let Some(on) = asked.backward_references {
        diagnostics.set_warn_backrefs(on);
    }
    if asked.one_thread {
        state.common.threads = Threads::count(1);
    }
    if asked.plain_messages {
        diagnostics.set_color(ColorMode::Never);
    }
    state.pe.force_exe_suffix |= asked.exe_suffix;
    settle_reports(asked, &mut state.diagnostics.args);
    let (layout, lld) = (&mut state.elf_layout, state.common.mode.lld());
    for section in [ShortSection::Text, ShortSection::Data, ShortSection::Bss] {
        if let Some(address) = layout.args.control.short_segment_starts[section as usize] {
            layout.set_short_section_start(section, Ok(address), lld).map_err(anyhow::Error::msg)?;
        }
    }
    let (args, dynamic) = (&mut state.common.args, &mut state.elf_dynamic);
    let exports = std::mem::take(&mut dynamic.exports);
    let mut files = Named {
        root: args.chroot.as_deref(),
        dirs: &state.input.lib_dirs,
        read: &mut args.aux_files,
        hash: &mut state.common.aux_hash,
    };
    let formats = &mut state.script.input_format_events;
    if let Some(name) = bald_args_plain::settle::settle(exports.iter(), &mut files, dynamic, formats)? {
        state.optimization.args.oformat = None;
        state.optimization.args.oformat_explicit = true;
        state.common.information.output_format = Some(name);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::apply;
    use bald_args_diagnostics::Diagnostics;
    use bald_args_state::ParseState;

    fn run(lld: bool, ld64: bool, flags: &[&str]) -> (ParseState<'static>, Diagnostics) {
        let (mut state, diagnostics) = (ParseState::default(), Diagnostics::default());
        state.set_lld(lld, Vec::new());
        diagnostics.set_lld(lld);
        for flag in flags {
            assert!(apply(&mut state.common, &mut state.elf_link, &diagnostics, ld64, flag), "{flag}");
        }
        (state, diagnostics)
    }

    #[test]
    fn effects_reach_the_shared_diagnostics() {
        let (state, diagnostics) = run(false, false, &["--fatal-warnings", "-w"]);
        assert!(!state.common.args.fatal_warnings && state.common.args.no_warnings);
        assert!(diagnostics.silenced() && state.elf_link.unresolved_diagnostics.retains_output());

        let (state, diagnostics) = run(true, false, &["--fatal-warnings", "--no-warnings"]);
        assert!(state.common.args.fatal_warnings && state.common.args.no_warnings);
        assert!(diagnostics.silenced() && !state.elf_link.unresolved_diagnostics.retains_output());

        let (state, diagnostics) = run(true, false, &["--noinhibit-exec"]);
        assert!(!diagnostics.silenced() && state.elf_link.unresolved_diagnostics.retains_output());
        assert!(!apply(&mut { state }.common, &mut Default::default(), &diagnostics, false, "--noinhibit_exec"));
    }
}
