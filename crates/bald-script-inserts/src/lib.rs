//! Resolve each INSERT range against the combined replacing SECTIONS list.
pub mod default_prefix;
use bald_script_expr::Expr;
use bald_script_sections::{Command, SecCommand, Sections};
type Result<T> = std::result::Result<T, bald_error::Diagnostic>;

pub fn apply(sections: &mut Sections) -> Result<()> {
    if sections.inserts.is_empty() {
        return Ok(());
    }
    // PROVIDE selection follows the source program, before INSERT moves
    // statements to their execution positions.
    let mut provides: Vec<_> = sections.effective_assignments().filter(|a| a.provide).map(|a| a.id).collect();
    provides.sort_unstable();
    sections.match_source_order = true;
    let inserts = std::mem::take(&mut sections.inserts);
    let mut commands: Vec<_> = sections.edit_commands(std::mem::take).into_iter().map(Some).collect();
    let mut order: Vec<_> = (0..commands.len()).collect();
    for insert in &inserts {
        let range = insert.commands.start..insert.commands.end;
        let group: Vec<_> = order.iter().copied().filter(|index| range.contains(index)).collect();
        // LLD looks for the anchor only to move outputs; assignments stay in place.
        if sections.lld && !group.iter().any(|&index| moves(commands[index].as_ref().unwrap())) {
            continue;
        }
        if sections.lld
            && let Some(anchor) = insert.anchor()
            && among_orphans(&order, &commands, &group, insert)
        {
            let mut outputs = Vec::new();
            for &index in &group {
                if let Some(Command::Output(output)) = commands[index].as_mut() {
                    output.overwrite_orphan = true;
                    outputs.push(output.name.clone());
                }
            }
            let (anchor, after) = (anchor.clone(), insert.after());
            sections.orphan_inserts.push(bald_script_decls::OrphanInsert { outputs, anchor, after });
            continue;
        }
        order.retain(|index| !range.contains(index));
        let base: Vec<_> = order.iter().map(|&index| commands[index].as_ref().unwrap()).collect();
        let at = insert_position(&base, insert, sections.lld)?;
        order.splice(at..at, group);
    }
    sections.cli_defined.reorder(&order);
    let mut reordered: Vec<_> = order.into_iter().map(|index| commands[index].take().unwrap()).collect();
    let active =
        |assignment: &bald_script_expr::Assign| !assignment.provide || provides.binary_search(&assignment.id).is_ok();
    let retained: Vec<_> = reordered
        .iter()
        .enumerate()
        .filter_map(|(at, command)| (!matches!(command, Command::Assign(a) if !active(a))).then_some(at))
        .collect();
    sections.cli_defined.reorder(&retained);
    reordered.retain(|command| !matches!(command, Command::Assign(a) if !active(a)));
    for command in &mut reordered {
        if let Command::Output(output) = command {
            output.body.retain(|item| !matches!(item, SecCommand::Assign(a) if !active(a)));
        }
    }
    sections.replace_commands(reordered);
    Ok(())
}
/// Whether LLD would find `insert`'s anchor among the orphans, if at all: no other
/// description has the name, or one that is placed as an orphan is.
fn among_orphans(
    order: &[usize],
    commands: &[Option<Command>],
    group: &[usize],
    insert: &bald_script_decls::Insert,
) -> bool {
    let named = |&&index: &&usize| {
        commands[index].as_ref().and_then(Command::output).is_some_and(|output| Some(&output.name) == insert.anchor())
    };
    match order.iter().filter(|index| !group.contains(index)).find(named) {
        Some(&index) => {
            commands[index].as_ref().and_then(Command::output).is_some_and(|output| output.overwrite_orphan)
        }
        // (Nothing is beside itself.)
        None => !group.iter().any(|index| named(&index)),
    }
}
fn moves(command: &Command) -> bool {
    matches!(command, Command::Output(_) | Command::Discard(_))
}
/// Where GNU ld puts an INSERT's commands: after the named description, or
/// after the one before it for BEFORE; past the symbol assignments there,
/// but ahead of a `.` assignment, which positions what follows it.
fn insert_position(commands: &[&Command], insert: &bald_script_decls::Insert, lld: bool) -> Result<usize> {
    let Some(anchor) = insert.anchor() else { return Ok(commands.len()) };
    let named = |command: &&Command| matches!(command,Command::Output(os) if &os.name==anchor);
    let Some(found) = commands.iter().position(named) else {
        return Err(format!("{} not found for insert", anchor).into());
    };
    if lld {
        return Ok(found + usize::from(insert.after()));
    }
    let (from, mut ignore_dot) = match insert.after() {
        true => (found + 1, false),
        false => match commands[..found].iter().rposition(|command| moves(command)) {
            Some(before) => (before + 1, false),
            // Before the first description: past the `.` assignment that
            // starts the script, which GNU ld's walk passes over.
            None => (0, true),
        },
    };
    let mut dot = None;
    for (at, command) in commands.iter().enumerate().skip(from) {
        match command {
            Command::Assign(assign) if dot.is_none() && assign.is_dot() => {
                if !ignore_dot {
                    dot = Some(at);
                }
                ignore_dot = false;
            }
            Command::Assign(_) | Command::Assert(..) => {}
            Command::Output(_) | Command::Discard(_) => return Ok(dot.unwrap_or(at)),
        }
    }
    Ok(commands.len())
}

/// The INSERT groups that hold `command`, in order, with their positions.
pub fn groups_at(
    sections: &Sections,
    command: usize,
) -> impl Iterator<Item = (usize, &bald_script_decls::Insert, std::ops::Range<usize>)> {
    let range = sections.insert_index.moving(&sections.inserts, command);
    groups_in(sections, range).filter(move |(_, _, commands)| commands.contains(&command))
}

/// The first INSERT group whose commands start at `command`.
pub fn group_from(sections: &Sections, command: usize) -> Option<(&bald_script_decls::Insert, std::ops::Range<usize>)> {
    let range = sections.insert_index.starting(&sections.inserts, command);
    let (_, insert, commands) = groups_in(sections, range).find(|(_, _, commands)| commands.start == command)?;
    Some((insert, commands))
}

fn groups_in(
    sections: &Sections,
    range: std::ops::Range<usize>,
) -> impl Iterator<Item = (usize, &bald_script_decls::Insert, std::ops::Range<usize>)> {
    let count = sections.commands().len();
    range.clone().zip(&sections.inserts[range]).map(move |(index, insert)| {
        let end = insert.commands.end.min(count);
        (index, insert, insert.commands.start.min(end)..end)
    })
}

/// A leading GNU INSERT assignment fixes the next description's address.
/// Stop at the previous output or group boundary so it cannot leak to a
/// neighboring INSERT group or turn the whole default script into a script layout.
pub fn dot_owns_address(sections: &Sections, command: usize) -> bool {
    !sections.lld
        && groups_at(sections, command).any(|(_, _, group)| {
            sections.commands()[group.start..command]
                .iter()
                .rev()
                .take_while(|command| !matches!(command, Command::Output(_)))
                .any(|command| matches!(command, Command::Assign(_)))
        })
}

/// Converge only when INSERT commands can change an output's geometry.
pub fn needs_reflow(sections: &Sections) -> bool {
    needs_address_reflow(sections) || has_body_alignment(sections)
}

pub fn has_body_alignment(sections: &Sections) -> bool {
    sections.commands().iter().any(|command| {
        matches!(command, Command::Output(output)
        if output.body.iter().any(|item| matches!(item, SecCommand::Assign(assign)
            if assign.is_dot() && assign.expr.any(&|expr| matches!(expr, Expr::Align(..))))))
    })
}

pub fn needs_address_reflow(sections: &Sections) -> bool {
    !sections.lld && sections.insert_groups().any(|(i, _)| !i.after() && i.anchor_bytes() == b".text")
        || sections.has_output_addresses()
        || !sections.regions().is_empty()
        || !sections.lld
            && sections.insert().is_some()
            && sections.commands().iter().enumerate().any(|(index, command)| {
                matches!(command, Command::Assign(assign) if assign.is_dot())
                    || matches!(command, Command::Output(_)) && dot_owns_address(sections, index)
            })
}

/// A replayed insertion-point address is a cursor hint, not an absolute segment base.
pub fn relative_address(sections: &Sections, command: usize) -> bool {
    !sections.command_owns_address(command) && groups_at(sections, command).next().is_some()
}

/// Replay geometry-changing LLD overwrites against the built-in layout. The
/// temporary INSERT context preserves output order but lets following sections
/// advance with a moved description instead of resetting to their old addresses.
#[cold]
pub fn overwrite_reflow(sections: &Sections, needs_reflow: impl FnOnce() -> bool) -> Option<Sections> {
    if !default_overwrite(sections) || !needs_reflow() {
        return None;
    }
    let mut replay = sections.clone();
    replay.default_precedes = false;
    replay.inserts.push(bald_script_decls::Insert::after_last(0..replay.commands().len()));
    replay.insert_index = Default::default();
    Some(replay)
}

/// An OVERWRITE-only script augments LLD's built-in descriptions.
pub fn default_overwrite(sections: &Sections) -> bool {
    sections.lld
        && sections.default_precedes
        && sections
            .commands()
            .iter()
            .any(|command| matches!(command, Command::Output(output) if output.overwrite_orphan))
}
