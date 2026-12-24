use bald_args_diagnostics::Diagnostics;
use bald_args_exports::{Definition, Export, Reports};
use bald_args_script::{load_dynamic_list, load_version_script};
use bald_args_state::{CommonState, ElfLinkState, ParseState};
use bald_args_unresolved::DiagnosticPolicy;
use bald_args_values::push_number;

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
    reports.error_execstack &= !asked.stack_no_error;
    reports.warn_rwx_segments = asked.writable_code.unwrap_or(reports.warn_rwx_segments);
    reports.warn_rwx_explicit |= asked.writable_code_explicit;
    reports.error_rwx_segments &= !asked.writable_code_no_error;
    reports.gdb_index = asked.gdb_index.unwrap_or(reports.gdb_index);
    reports.debug_names = asked.debug_names.unwrap_or(reports.debug_names);
    reports.no_warn_search_mismatch |= asked.hide_skipped_libraries;
    reports.cref &= !asked.no_cross_reference;
}

/// Pass on what the words that `front` read ask of the diagnostics and of the list of exports.
pub fn settle_front(diagnostics: &Diagnostics, state: &mut ParseState<'_>) -> anyhow::Result<()> {
    if state.common.args.no_warnings {
        diagnostics.silence();
        diagnostics.allow_recovered_errors();
    }
    if state.common.args.fatal_warnings {
        diagnostics.begin_fatal_warnings();
    }
    settle_reports(state.elf_link.reports, &mut state.diagnostics.args);
    let (args, hash) = (&mut state.common.args, &mut state.common.aux_hash);
    let (root, dynamic) = (args.chroot.as_deref(), &mut state.elf_dynamic);
    for export in std::mem::take(&mut dynamic.exports) {
        let export = match export {
            Export::Definition(Definition { name, value, position, group }) => {
                push_number(dynamic, name, value, position, group);
                continue;
            }
            Export::Versions(source) => {
                let places = (root, &state.input.lib_dirs[..source.dirs]);
                let text = (&mut dynamic.version_text, false);
                load_version_script(&mut args.aux_files, places, &source.path, text, hash)?;
                continue;
            }
            Export::InputFormat(position) => {
                state.script.input_format_events.push((position, false));
                continue;
            }
            Export::OutputFormat(name) => {
                state.optimization.args.oformat = None;
                state.optimization.args.oformat_explicit = true;
                state.common.information.output_format = Some(name);
                continue;
            }
            Export::Pattern(_) | Export::Data | Export::CppNew | Export::CppTypeinfo | Export::List(_) => export,
        };
        dynamic.dynamic_list_explicit |= !matches!(export, Export::Data);
        let list = &mut dynamic.args.dynamic_list;
        if let Export::List(source) = export {
            let places = (root, &state.input.lib_dirs[..source.dirs]);
            load_dynamic_list(&mut args.aux_files, places, &source.path, list, hash, false)?;
        } else {
            bald_args_exports::add(export, list.get_or_insert_with(Default::default))?;
        }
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
