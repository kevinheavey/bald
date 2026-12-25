//! The script of a library such as glibc's `libm.a`, read without the general parser.
use bald_library_script::{ARCH, FORMAT, Item, Word};
use bald_script_types::{IncludeLoader, OutputFormat, OutputFormatEvent, Script, ScriptInput};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Files inside each other. The general parser reports deeper ones.
const DEPTH: usize = 64;

/// The files of a whole script. Each can hold several more, so a few files could name each other many times.
const FILES: usize = 1000;

/// None if the script has commands that `bald_library_script::read` does not know, or
/// is not of the plain form that GNU ld and the general parser read alike.
/// INCLUDE finds its files with `load`, which can use the directories in `found`.
pub fn parse(
    data: &[u8],
    load: Option<&IncludeLoader<'_>>,
    found: Option<&std::cell::RefCell<Vec<PathBuf>>>,
) -> Option<Script> {
    let known = found.map_or(0, |found| found.borrow().len());
    let mut reader = Reader { script: Script::default(), load, found, groups: 0, files: 0 };
    if reader.add(data, None, 0).is_none() {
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
    files: usize,
}

impl Reader<'_> {
    fn add(&mut self, data: &[u8], include: Option<&Arc<Path>>, depth: usize) -> Option<()> {
        let spell = |word: Word| std::str::from_utf8(&data[word.start..word.end]).ok();
        for item in bald_library_script::read(data)? {
            let script = &mut self.script;
            match item {
                Item::Group => self.groups = self.groups.checked_add(1)?,
                Item::File(entry) => script.inputs.push(ScriptInput {
                    path: spell(entry.name)?.into(),
                    quoted: entry.quoted,
                    include: include.cloned(),
                    as_needed: entry.as_needed,
                    group: if entry.grouped { self.groups } else { 0 },
                    binary: false,
                    search_dirs: script.search_dirs.len(),
                }),
                Item::Format(others) => {
                    let mut names = vec![std::str::from_utf8(FORMAT).ok()?];
                    if let Some((big, little)) = others {
                        names.extend([spell(big)?, spell(little)?]);
                    }
                    let uniform = names.iter().all(|name| *name == names[0]);
                    script.target_constraints.push(if uniform { names[0].to_owned() } else { names.join(",") });
                    let names = names.into_iter().map(Into::into).collect();
                    let before_input = script.inputs.len();
                    script.output_formats.push(OutputFormatEvent { before_input, format: OutputFormat { names } });
                }
                Item::Arch => script.output_arch = Some(std::str::from_utf8(ARCH).ok()?.to_owned()),
                Item::Target => script.input_target = Some(false),
                Item::Dir(dir) => {
                    let dir = PathBuf::from(spell(dir)?);
                    if let Some(found) = self.found {
                        found.borrow_mut().push(dir.clone());
                    }
                    script.search_dirs.push(dir);
                }
                Item::Include(name) => {
                    self.files += 1;
                    if depth == DEPTH || self.files > FILES {
                        return None;
                    }
                    let name = Arc::from(Path::new(spell(name)?));
                    let text = self.load?(&name).ok()?;
                    self.add(&text, Some(&name), depth + 1)?;
                }
            }
        }
        Some(())
    }
}
