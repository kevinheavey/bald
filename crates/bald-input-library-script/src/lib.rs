//! The script of a library such as glibc's `libm.a`, read without the general parser.
use bald_library_script::{ARCH, FORMAT, Gather, Item, Word, gather};
use bald_script_types::{IncludeLoader, OutputFormat, OutputFormatEvent, Script, ScriptInput};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// None if the script has commands that `bald_library_script::read` does not know, or
/// is not of the plain form that GNU ld and the general parser read alike.
/// INCLUDE finds its files with `load`, which can use the directories in `found`.
pub fn parse(
    data: &[u8],
    load: Option<&IncludeLoader<'_>>,
    found: Option<&std::cell::RefCell<Vec<PathBuf>>>,
) -> Option<Script> {
    let known = found.map_or(0, |found| found.borrow().len());
    let mut reader = Reader { script: Script::default(), load, found, groups: 0 };
    if gather(&mut reader, data).is_none() {
        if let Some(found) = found {
            found.borrow_mut().truncate(known);
        }
        return None;
    }
    reader.script.input_command_ends = vec![0; reader.script.inputs.len()];
    Some(reader.script)
}

struct Reader<'a> {
    script: Script,
    load: Option<&'a IncludeLoader<'a>>,
    found: Option<&'a std::cell::RefCell<Vec<PathBuf>>>,
    groups: u32,
}

const FORMAT_NAME: &str = ascii(FORMAT);
const ARCH_NAME: &str = ascii(ARCH);

const fn ascii(name: &'static [u8]) -> &'static str {
    match std::str::from_utf8(name) {
        Ok(name) => name,
        Err(_) => panic!("not ASCII"),
    }
}

#[inline]
fn spell(text: &[u8], word: Word) -> Option<&str> {
    std::str::from_utf8(&text[word.start..word.end]).ok()
}

impl Gather for Reader<'_> {
    type Source = Arc<Path>;

    fn take(&mut self, include: Option<&Arc<Path>>, text: &[u8], item: Item) -> Option<()> {
        let script = &mut self.script;
        match item {
            Item::Group => self.groups = self.groups.checked_add(1)?,
            Item::File(entry) => script.inputs.push(ScriptInput {
                path: spell(text, entry.name)?.into(),
                quoted: entry.quoted,
                include: include.cloned(),
                as_needed: entry.as_needed,
                group: if entry.grouped { self.groups } else { 0 },
                binary: false,
                search_dirs: script.search_dirs.len(),
            }),
            Item::Format(others) => {
                let mut names = vec![FORMAT_NAME.into()];
                let mut constraint = FORMAT_NAME.to_owned();
                if let Some((big, little)) = others {
                    let (big, little) = (spell(text, big)?, spell(text, little)?);
                    if big != FORMAT_NAME || little != FORMAT_NAME {
                        constraint = [FORMAT_NAME, big, little].join(",");
                    }
                    names.push(big.into());
                    names.push(little.into());
                }
                script.target_constraints.push(constraint);
                let before_input = script.inputs.len();
                script.output_formats.push(OutputFormatEvent { before_input, format: OutputFormat { names } });
            }
            Item::Arch => script.output_arch = Some(ARCH_NAME.to_owned()),
            Item::Target => script.input_target = Some(false),
            Item::Dir(dir) => {
                let dir = PathBuf::from(spell(text, dir)?);
                if let Some(found) = self.found {
                    found.borrow_mut().push(dir.clone());
                }
                script.search_dirs.push(dir);
            }
            Item::Include(_) => {}
        }
        Some(())
    }

    fn include(&mut self, text: &[u8], name: Word) -> Option<(Vec<u8>, Arc<Path>)> {
        let name = Arc::from(Path::new(spell(text, name)?));
        Some((self.load?(&name).ok()?, name))
    }
}
