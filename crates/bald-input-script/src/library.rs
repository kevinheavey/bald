//! The script of a library such as glibc's `libm.a`, read without the general parser.
use bald_library_script::Word;
use bald_script_types::{OutputFormat, OutputFormatEvent, Script, ScriptInput};

/// None if the script has other commands than INPUT, GROUP and OUTPUT_FORMAT, or
/// is not of the plain form that GNU ld and the general parser read alike.
pub fn parse(data: &[u8]) -> Option<Script> {
    let read = bald_library_script::read(data)?;
    let spell = |word: Word| std::str::from_utf8(&data[word.start..word.end]).ok();
    let mut inputs = Vec::with_capacity(read.entries.len());
    for entry in &read.entries {
        inputs.push(ScriptInput {
            path: spell(entry.name)?.into(),
            quoted: entry.quoted,
            include: None,
            as_needed: entry.as_needed,
            group: entry.group,
            binary: false,
            search_dirs: 0,
        });
    }
    let mut script = Script { input_command_ends: vec![0; inputs.len()], inputs, ..Script::default() };
    for format in &read.formats {
        let mut names = vec![std::str::from_utf8(bald_library_script::FORMAT).ok()?];
        if let Some((big, little)) = format.others {
            names.extend([spell(big)?, spell(little)?]);
        }
        let uniform = names.iter().all(|name| *name == names[0]);
        script.target_constraints.push(if uniform { names[0].to_owned() } else { names.join(",") });
        let names = names.into_iter().map(Into::into).collect();
        script.output_formats.push(OutputFormatEvent { before_input: format.before, format: OutputFormat { names } });
    }
    Some(script)
}
