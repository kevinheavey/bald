//! The script of a library such as glibc's `libm.a`, read without the general parser.
use bald_script_types::{OutputFormat, OutputFormatEvent, Script, ScriptInput};

/// None if the script is not of the plain form that GNU ld and the general
/// parser read alike.
pub fn parse(data: &[u8]) -> Option<Script> {
    let (format, entries) = bald_library_script::read(data)?;
    let mut inputs = Vec::with_capacity(entries.len());
    for entry in &entries {
        inputs.push(ScriptInput {
            path: std::str::from_utf8(&data[entry.name.start..entry.name.end]).ok()?.into(),
            quoted: false,
            include: None,
            as_needed: entry.as_needed,
            group: entry.group,
            binary: false,
            search_dirs: 0,
        });
    }
    let mut script = Script { input_command_ends: vec![0; inputs.len()], inputs, ..Script::default() };
    if format {
        let name = str::from_utf8(bald_library_script::FORMAT).ok()?;
        script.target_constraints.push(name.to_owned());
        script
            .output_formats
            .push(OutputFormatEvent { before_input: 0, format: OutputFormat { names: vec![name.into()] } });
    }
    Some(script)
}
