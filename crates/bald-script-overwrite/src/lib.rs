//! Replace output descriptions and preserve OVERWRITE_SECTIONS discards.
use bald_script_sections::Command;
use rustc_hash::FxHashMap;

pub fn apply(commands: &mut Vec<Command>, overwrite: Vec<Command>, saw_sections: bool) {
    // The first description of each name is the one that is replaced.
    let mut described = FxHashMap::default();
    if saw_sections && !overwrite.is_empty() {
        for (index, command) in commands.iter().enumerate() {
            if let Command::Output(output) = command
                && !output.overwrite_orphan
            {
                described.entry(output.name.clone()).or_insert(index);
            }
        }
    }
    for command in overwrite {
        let Command::Output(mut output) = command else {
            commands.push(command);
            continue;
        };
        output.overwrite = true;
        output.overwrite_orphan = true;
        if let Some(&index) = described.get(&output.name) {
            output.overwrite_orphan = false;
            commands[index] = Command::Output(output);
        } else {
            commands.push(Command::Output(output));
        }
    }
}

/// Positional OVERWRITE_SECTIONS is supported without a missing -T warning.
pub fn warns_positional(commands: &[Command]) -> bool {
    commands.iter().any(|command| matches!(command, Command::Output(output) if !output.overwrite))
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_script_sections::OutputSection;

    fn output(name: &str, mark: u32) -> Command {
        Command::Output(Box::new(OutputSection { name: name.into(), overlay: Some(mark), ..Default::default() }))
    }

    #[test]
    fn the_last_description_replaces_the_first_of_its_name() {
        let mut commands = vec![output(".a", 1), output(".b", 2), output(".a", 3)];
        apply(&mut commands, vec![output(".a", 4), output(".c", 5), output(".a", 6), output(".c", 7)], true);
        let found: Vec<_> = (commands.iter())
            .map(|command| {
                let output = command.output().unwrap();
                (output.name.as_bytes(), output.overlay, output.overwrite, output.overwrite_orphan)
            })
            .collect();
        let expected: [(&[u8], _, _, _); 5] = [
            (b".a", Some(6), true, false),
            (b".b", Some(2), false, false),
            (b".a", Some(3), false, false),
            (b".c", Some(5), true, true),
            (b".c", Some(7), true, true),
        ];
        assert_eq!(found, expected);
    }
}
