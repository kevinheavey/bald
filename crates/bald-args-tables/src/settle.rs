//! What the parser does, after the words that `bald-args-plain` reads, with
//! the requests that they left.
use bald_args_exports::{Definition, Export, Source};
use bald_args_state::ElfDynamicState;
use bald_args_values::store_number;
use bald_input_script::CliScriptOrder;
use bald_version_script::{CheckedText, DynamicList};

/// What needs files, or belongs to linker scripts.
pub trait Files {
    type Error;
    /// Read a version script.
    fn versions(&mut self, source: &Source, text: &mut Vec<CheckedText>) -> Result<(), Self::Error>;
    /// Add names to the list of exports.
    fn names(&mut self, export: &Export, list: &mut Option<DynamicList>) -> Result<(), Self::Error>;
    /// Note where a number is defined, for a linker script that may follow.
    fn place(&mut self, order: &mut Option<Box<CliScriptOrder>>, position: usize, numbers: usize);
}

/// Pass the requests on, in the order of the command. The result is the last `--oformat`.
pub fn settle<'requests, I: Iterator<Item = &'requests Export>, F: Files>(
    exports: I,
    files: &mut F,
    dynamic: &mut ElfDynamicState,
    formats: &mut Vec<(usize, bool)>,
) -> Result<Option<String>, F::Error> {
    let mut output = None;
    for export in exports {
        match export {
            Export::Definition(Definition { name, value, position, group }) => {
                files.place(&mut dynamic.cli_script_order, *position, dynamic.args.defsyms.len());
                store_number(dynamic, name.clone(), *value, *position, *group);
            }
            Export::Versions(source) => files.versions(source, &mut dynamic.version_text)?,
            Export::InputFormat(position) => formats.push((*position, false)),
            Export::OutputFormat(name) => output = Some(name.clone()),
            Export::Data => files.names(export, &mut dynamic.args.dynamic_list)?,
            Export::Pattern(_) | Export::CppNew | Export::CppTypeinfo | Export::List(_) => {
                dynamic.dynamic_list_explicit = true;
                files.names(export, &mut dynamic.args.dynamic_list)?;
            }
        }
    }
    Ok(output)
}
