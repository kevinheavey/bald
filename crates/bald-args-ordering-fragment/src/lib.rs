use anyhow::{Result, ensure};
use bald_script_sections::{Command, InputSpec, InputSpecId, SecCommand, Sections};
use bald_script_sort_kind::{FileSort, SortKind};

#[cold]
pub fn apply(elf: &mut bald_args_elf::ElfArgs) -> Result<()> {
    if elf.linking.ld_lld || elf.output_kind.is_relocatable() {
        return Ok(());
    }
    let Some(fragment) = elf.layout.section_ordering_script.take() else { return Ok(()) };
    // Definitions and MEMORY replay the script as the command line gave it, so
    // that copy needs the additions too.
    if let Some(original) = elf.script.cli_script_order.as_mut().and_then(|order| order.original_sections.as_mut()) {
        *original = combine(Some(std::mem::take(original)), *fragment.clone())?;
    }
    let base = elf.script.script_sections.take().map(std::sync::Arc::unwrap_or_clone);
    let combined = combine(base, *fragment)?;
    elf.script.defsyms_only = false;
    elf.script.script_sections = Some(std::sync::Arc::new(combined));
    Ok(())
}

fn combine(base: Option<Sections>, mut fragment: Sections) -> Result<Sections> {
    // An INSERT script adds to the default script rather than replacing it.
    let inserting = base.as_ref().is_some_and(|base| base.insert().is_some_and(|insert| insert.anchor().is_some()));
    let replacing =
        !inserting && base.as_ref().is_some_and(|base| base.commands().iter().any(|c| c.output().is_some()));
    for output in fragment.commands().iter().filter_map(Command::output) {
        let exists = if replacing {
            base.as_ref().unwrap().commands().iter().filter_map(Command::output).any(|o| o.name == output.name)
        } else {
            bald_script_decls::default_script_section(output.name.as_bytes())
        };
        ensure!(exists, "section-ordering-file: output section {} must already exist", output.name);
    }
    Ok(if replacing {
        let base = base.unwrap();
        let end = base.commands().len();
        let mut combined = bald_script_append::append(base, fragment);
        combined.edit_commands(|commands| {
            let tail = commands.split_off(end);
            // GNU ld splices an output's additions, in file order, before
            // its first input pattern.
            let mut ends = rustc_hash::FxHashMap::default();
            for command in tail {
                if let Command::Output(addition) = command {
                    let (index, target) = commands
                        .iter_mut()
                        .enumerate()
                        .find_map(|(index, command)| match command {
                            Command::Output(output) if output.name == addition.name => Some((index, output)),
                            Command::Output(_) | Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => None,
                        })
                        .unwrap();
                    let at = ends.entry(index).or_insert_with(|| {
                        target.body.iter().position(|item| item.input().is_some()).unwrap_or(target.body.len())
                    });
                    let count = addition.body.len();
                    target.body.splice(*at..*at, addition.body);
                    *at += count;
                } else {
                    commands.push(command);
                }
            }
        });
        let count = combined.commands().len();
        for insert in &mut combined.inserts {
            insert.commands.end = insert.commands.end.min(count);
        }
        // A section goes to the first pattern in rank order that matches it.
        // Number the moved patterns by where they now stand.
        bald_script_append::append(combined, Sections::default())
    } else {
        let mut flags: Vec<_> = (0..fragment.spec_count())
            .map(|index| {
                let rank = InputSpecId::from_usize_unchecked(index);
                (false, fragment.sort_kind(rank), fragment.file_sort(rank))
            })
            .collect();
        for spec in fragment.commands().iter().flat_map(Command::input_specs) {
            flags[spec.rank.index()].0 = spec.keep;
        }
        fragment.edit_commands(|commands| {
            merge_repeated(commands);
            for output in commands.iter_mut().filter_map(|command| match command {
                Command::Output(output) => Some(output),
                Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => None,
            }) {
                output.ordering_fragment = true;
                output.overwrite_orphan = true;
                let rank = InputSpecId::from_usize_unchecked(flags.len());
                flags.push((false, SortKind::None, FileSort::None));
                output.body.push(SecCommand::Input(InputSpec::wildcard(rank, output.name.as_bytes() == b".bss")));
            }
        });
        fragment.replace_spec_flags(flags);
        let mut combined = match base {
            Some(base) => bald_script_append::append(base, fragment),
            None => fragment,
        };
        if !inserting {
            combined.default_precedes = true;
            combined.inserts = vec![bald_script_decls::Insert::after_last(0..combined.commands().len())];
        }
        combined
    })
}

/// GNU ld adds repeated descriptions of an output to it one after another.
fn merge_repeated(commands: &mut Vec<Command>) {
    let mut first = rustc_hash::FxHashMap::default();
    let mut merged: Vec<Command> = Vec::with_capacity(commands.len());
    for command in commands.drain(..) {
        if let Command::Output(output) = &command
            && let Some(&index) = first.get(&output.name)
            && let Command::Output(target) = &mut merged[index]
        {
            target.body.extend_from_slice(&output.body);
            continue;
        }
        if let Command::Output(output) = &command {
            first.insert(output.name.clone(), merged.len());
        }
        merged.push(command);
    }
    *commands = merged;
}
