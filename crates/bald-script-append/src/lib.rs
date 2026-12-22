//! GNU positional commands follow the selected explicit/default script.
use bald_script_expr::{AssignId, DataCommandId};
use bald_script_sections::{Command, InputSpec, InputSpecId, SecCommand, Sections};

pub fn append(mut before: Sections, mut after: Sections) -> Sections {
    let mut memory = bald_script_types::memory::Memory::capture(Some(&before)).unwrap_or_default();
    memory.observe(&after);
    let (regions, aliases) = (memory.regions, memory.aliases);
    let mut phdrs = before.phdrs().to_vec();
    phdrs.extend_from_slice(after.phdrs());
    // A class's patterns keep one rank at every reference and in its
    // definition: ranks stay as they are, `after`'s behind all of `before`'s.
    // `after` may know classes of `before`, whose ranks it then takes over.
    // So do OVERWRITE_SECTIONS patterns, which match in that order.
    let overwrites = |sections: &Sections| sections.commands().iter().any(|c| c.output().is_some_and(|o| o.overwrite));
    let keep_ranks = before.classes.is_some() || after.classes.is_some() || overwrites(&before) || overwrites(&after);
    let rank_offset = before.spec_flags().len();
    let mut shared = rustc_hash::FxHashMap::default();
    let flags: Vec<_> = if keep_ranks {
        if let (Some(known), Some(added)) = (before.classes.as_deref(), after.classes.as_deref()) {
            for (name, class) in added {
                let inputs = known.get(name).map(|class| class.inputs.as_slice()).unwrap_or_default();
                shared.extend(class.inputs.iter().zip(inputs).map(|(new, old)| (new.rank, old.rank)));
            }
        }
        before.spec_flags().iter().chain(after.spec_flags()).copied().collect()
    } else {
        [&before, &after]
            .into_iter()
            .flat_map(|source| source.commands().iter().flat_map(Command::input_specs).map(move |spec| (source, spec)))
            .map(|(source, spec)| (spec.keep, source.sort_kind(spec.rank), source.file_sort(spec.rank)))
            .collect()
    };
    let offset = before.commands().len();
    let mut commands = before.edit_commands(std::mem::take);
    commands.append(&mut after.edit_commands(std::mem::take));
    let mut selection = bald_script_assignments::parsed::Parsed::default();
    let (mut assignment, mut data, mut spec) = (0, 0, 0);
    let mut renumber_spec = |input: &mut InputSpec, source: usize| {
        if !keep_ranks {
            input.rank = InputSpecId::from_u32(spec);
        } else if source == 1 {
            let moved = || InputSpecId::from_usize_unchecked(rank_offset + input.rank.index());
            input.rank = shared.get(&input.rank).copied().unwrap_or_else(moved);
        }
        spec += 1;
    };
    for (index, command) in commands.iter_mut().enumerate() {
        let source = usize::from(index >= offset);
        match command {
            Command::Assign(assign) => {
                assign.id = AssignId::from_u32(assignment);
                assignment += 1;
                selection.observe(assign);
            }
            Command::Output(output) => {
                for item in &mut output.body {
                    match item {
                        SecCommand::Assign(assign) => {
                            assign.id = AssignId::from_u32(assignment);
                            assignment += 1;
                            selection.observe(assign);
                        }
                        SecCommand::Data(value) => {
                            value.id = DataCommandId::from_u32(data);
                            data += 1;
                        }
                        SecCommand::Input(input) => renumber_spec(input, source),
                        SecCommand::Fill(_) => {}
                    }
                }
            }
            Command::Discard(inputs) => inputs.iter_mut().for_each(|input| renumber_spec(input, source)),
            Command::Assert(..) => {}
        }
    }
    if let Some(classes) = after.classes.as_deref_mut() {
        classes.values_mut().flat_map(|class| &mut class.inputs).for_each(|input| renumber_spec(input, 1));
    }
    let mut inserts = std::mem::take(&mut before.inserts);
    let previous_end = inserts.last().map_or(offset, |insert| insert.commands.end);
    for (index, mut insert) in std::mem::take(&mut after.inserts).into_iter().enumerate() {
        if insert.anchor().is_none() {
            continue;
        }
        insert.commands.start = if !before.lld && index == 0 { previous_end } else { insert.commands.start + offset };
        insert.commands.end += offset;
        inserts.push(insert);
    }
    // LLD marks an OVERWRITE_SECTIONS-only script so; a later INSERT group
    // keeps its own range and leaves the default layout in place.
    let overwritten = before.lld && before.default_precedes && inserts.iter().any(|insert| insert.anchor().is_some());
    if before.default_precedes && !overwritten {
        if inserts.iter().any(|insert| insert.anchor().is_some()) {
            // An implicit append marker is not a source INSERT. The first
            // real INSERT owns that preceding program and the virtual default.
            inserts.retain(|insert| insert.anchor().is_some());
            inserts[0].commands.start = 0;
        } else {
            inserts = vec![bald_script_decls::Insert::after_last(0..commands.len())];
        }
    }
    let mut combined = Sections::from_parsed(commands, flags, inserts, regions, aliases, phdrs);
    combined.classes = match (before.classes.take(), after.classes.take()) {
        (Some(mut before), Some(after)) => {
            before.extend(*after);
            Some(before)
        }
        (before, after) => before.or(after),
    };

    combined.cli_defined = std::mem::take(&mut before.cli_defined);
    combined.cli_defined.append(std::mem::take(&mut after.cli_defined));
    combined.seed_assignments(selection);
    combined.pending_inserts = before.pending_inserts || after.pending_inserts;
    combined.default_precedes = before.default_precedes && !overwritten;
    combined.common_before_default = before.common_before_default;
    combined.check_assignment_arithmetic = before.check_assignment_arithmetic || after.check_assignment_arithmetic;
    combined.lld = before.lld;
    combined.default_bounds_provided = before.default_bounds_provided;
    combined.z = before.z;
    combined.set_common_page_size(before.common_page_size());
    combined.set_overrides(before.overrides().clone());
    if before.sane_expr() || after.sane_expr() {
        combined.set_sane_expr();
    }
    if before.discards_orphans() || after.discards_orphans() {
        combined.set_discard_orphans();
    }
    combined
}
