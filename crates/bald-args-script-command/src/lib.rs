use anyhow::Result;
use bald_args_script::{LinkerScriptState, ScriptInputMode, apply_linker_script};
use bald_args_state::{
    CommonState, DefaultScript, ElfDynamicState, ElfLinkState, InputState, ParseState, PrintRequest, ScriptState,
    require_anchors,
};

pub struct State<'state, 'arg> {
    pub input: &'state mut InputState<'arg>,
    pub common: &'state mut CommonState<'arg>,
    pub elf_dynamic: &'state mut ElfDynamicState,
    pub elf_link: &'state mut ElfLinkState,
    pub script: &'state mut ScriptState,
}

pub fn apply(mut state: State<'_, '_>, path: &str, default: bool) -> Result<()> {
    if default {
        DefaultScript::choose(&mut state.script.default_script, path.to_owned(), state.common.mode.lld());
        return Ok(());
    }
    state.script.explicit_script = true;
    if !state.common.mode.lld() {
        let script = &mut *state.script;
        if script.script_names.iter().any(|name| name == path) || script.included_names.iter().any(|name| name == path)
        {
            return Err(repeated(path));
        }
        script.script_names.push(path.to_owned());
    }
    apply_now::<false>(&mut state, path)?;
    let script = &*state.script;
    match script.script_names.iter().find(|name| script.included_names.iter().any(|include| *include == name.as_str()))
    {
        Some(name) => Err(repeated(name)),
        None => Ok(()),
    }
}

/// GNU ld refuses to read a `-T` script again, also as an input file.
pub fn check_repeated_inputs(state: &ParseState<'_>) -> Result<()> {
    let names = &state.script.script_names;
    if names.is_empty() {
        return Ok(());
    }
    let positional = state.input.inputs.iter().filter(|input| input.direct).filter_map(|input| input.kind.file_path());
    match positional.into_iter().find(|path| names.iter().any(|name| name == path)) {
        Some(path) => Err(repeated(path)),
        None => Ok(()),
    }
}

#[cold]
fn repeated(path: &str) -> anyhow::Error {
    bald_error::invalid_invocation(format!("linker script file '{path}' appears multiple times"))
}

pub fn finish_default(state: &mut ParseState<'_>) -> Result<()> {
    let Some(DefaultScript { path, superseded }) = state.script.default_script.take() else { return Ok(()) };
    let lld = state.common.mode.lld();
    let suppressed = state.script.search_dirs.1 || lld && state.script.explicit_script;
    if lld {
        if matches!(state.common.deferred_print, Some(PrintRequest::Help | PrintRequest::Version)) {
            return Ok(());
        }
        let mut errors = Vec::new();
        let mut check = |path: &str| {
            bald_args_script::check_default_path(
                state.common.args.chroot.as_deref(),
                path,
                &state.input.lib_dirs,
                &mut state.common.aux_hash,
                state.script.file_remap.as_ref().map(|remap| &remap.0),
            )
        };
        for earlier in superseded {
            if let Err(error) = check(&earlier) {
                errors.push(error);
            }
        }
        // LLD opens all default files before interpreting the surviving script.
        // A selected winner is opened by apply_now on the success path.
        if (suppressed || !errors.is_empty())
            && let Err(error) = check(&path)
        {
            errors.push(error);
        }
        if !errors.is_empty() {
            return Err(path_errors(errors));
        }
    }
    if suppressed {
        return Ok(());
    }
    apply_now::<true>(
        &mut State {
            input: &mut state.input,
            common: &mut state.common,
            elf_dynamic: &mut state.elf_dynamic,
            elf_link: &mut state.elf_link,
            script: &mut state.script,
        },
        &path,
    )
}

#[cold]
fn path_errors(mut errors: Vec<anyhow::Error>) -> anyhow::Error {
    if errors.len() == 1 {
        return errors.pop().unwrap();
    }
    let text = errors.iter().map(|error| format!("{error:#}")).collect::<Vec<_>>().join("\n");
    let first = bald_error::categorize(bald_error_core::ErrorKind::InvalidInvocation, errors.swap_remove(0));
    bald_error::message(first.kind(), text).into_anyhow()
}

fn apply_now<const DEFAULT: bool>(state: &mut State<'_, '_>, path: &str) -> Result<()> {
    let position = if DEFAULT { usize::MAX } else { state.input.inputs.len() };
    bald_args_defsym_order::implicit::before_script(state.elf_dynamic);
    let group = state.input.group();
    let first_assignment = state
        .script
        .script_sections
        .as_ref()
        .and_then(|script| script.symbol_assignments().map(|assign| assign.id.get()).max())
        .map_or(0, |id| id + 1);

    let previous_target = state.script.target_output.take();
    apply_linker_script(
        path,
        LinkerScriptState {
            file_remap: state.script.file_remap.as_ref().map(|remap| &remap.0),
            pages: (state.elf_link.z.max_page_size, state.elf_link.z.flags.common_page_size),
            default_max_page_size: 0x1000,
            lld: state.common.mode.lld(),
            no_standard_libraries: state.common.information.no_standard_libraries,
            cli_script_order: &mut state.elf_dynamic.cli_script_order,
            sections: &mut state.script.script_sections,
            insert_text: &mut state.script.insert_text,
            entry: &mut state.script.script_entry,
            lib_dirs: &mut state.input.lib_dirs,
            search_dirs: &mut state.script.search_dirs,
            aux_hash: &mut state.common.aux_hash,
            aux_files: &mut state.common.args.aux_files,
            included_names: &mut state.script.included_names,
            targets: &mut state.script.script_targets,
            target_output: &mut state.script.target_output,
            format_events: &mut state.script.format_events,
            output_arch: &mut state.script.script_output_arch,
            output: &mut state.script.output_from_script,
            startup: &mut state.script.startup_file,
            externs: &mut state.elf_dynamic.args.undefined,
            force_common: &mut state.elf_link.args.force_common,
            force_group_allocation: &mut state.script.force_group_allocation,
            linker_version: state.script.linker_version,
            inhibit_common: &mut state.elf_link.args.no_define_common,
            version_text: &mut state.elf_dynamic.version_text,
            no_cross_refs: &mut state.elf_link.args.no_cross_refs,
            inputs: &mut state.input.inputs,
            no_input_scripts: &mut state.script.no_input_scripts,
            root: state.common.args.chroot.as_deref(),
            warnings: &mut state.script.warnings,
        },
        ScriptInputMode {
            as_needed: state.input.as_needed,
            copy_needed: state.input.copy_needed,
            whole_archive: state.input.whole_archive,
            link_static: state.input.link_static,
            group,
            lazy: state.input.groups.lazy(),
            binary: state.input.binary_format,
        },
    )?;
    if state.common.mode.lld() && state.script.script_entry.is_some() {
        state.elf_dynamic.cli_script_order.get_or_insert_default().entry_position.get_or_insert(position.into());
    }
    // GNU ld also reads a -T script where it stands: its TARGET sets the
    // format of the command-line inputs after it, as `-b` does.
    if let Some((_, binary)) = state.script.target_output {
        state.input.binary_format = binary;
        state.script.input_format_events.push((state.input.inputs.len(), binary));
    } else {
        state.script.target_output = previous_target;
    }
    if !state.common.mode.lld() && state.script.search_dirs.1 {
        let sections = state.script.script_sections.get_or_insert_with(|| {
            bald_script_sections::Sections::from_parsed(
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        });
        // A directive-only replacement also removes the built-in insertion anchors.
        require_anchors(&mut sections.inserts, &mut sections.pending_inserts, |insert| insert.anchor().is_some());
    }
    if !state.common.mode.lld()
        && let Some(script) = &state.script.script_sections
    {
        state.elf_dynamic.args.extraction_definitions.extend(
            script
                .symbol_assignments()
                .filter(|assign| assign.id.get() >= first_assignment)
                .map(|assign| (assign.name.as_bytes().to_vec(), position, assign.provide, group)),
        );
    }
    if !DEFAULT && state.script.script_position.is_none() && state.script.script_sections.is_some() {
        state.script.script_position = Some(state.input.inputs.len());
        state.script.script_group = group;
    }
    bald_args_defsym_order::implicit::record_script_counts::<DEFAULT>(state.elf_dynamic);
    Ok(())
}
