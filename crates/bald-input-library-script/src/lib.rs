//! The script of a library such as glibc's `libm.a`, read without the general parser.
use bald_library_script::parts::{Files, Format, Parts, Reader};
use bald_library_script::{ARCH, FORMAT, gather};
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
    let mut reader = Reader::new(Disk { load, found, names: Vec::new() });
    if gather(&mut reader, data).is_none() {
        if let Some(found) = found {
            found.borrow_mut().truncate(known);
        }
        return None;
    }
    Some(script(reader.parts, &reader.files.names))
}

struct Disk<'a> {
    load: Option<&'a IncludeLoader<'a>>,
    found: Option<&'a std::cell::RefCell<Vec<PathBuf>>>,
    /// The names of the files that INCLUDE opened.
    names: Vec<Arc<Path>>,
}

impl Files for Disk<'_> {
    fn add(&mut self, dir: &str) {
        if let Some(found) = self.found {
            found.borrow_mut().push(dir.into());
        }
    }

    fn open(&mut self, name: &str) -> Option<Vec<u8>> {
        let name = Arc::from(Path::new(name));
        let text = self.load?(&name).ok()?;
        self.names.push(name);
        Some(text)
    }
}

const FORMAT_NAME: &str = ascii(FORMAT);
const ARCH_NAME: &str = ascii(ARCH);

const fn ascii(name: &'static [u8]) -> &'static str {
    match std::str::from_utf8(name) {
        Ok(name) => name,
        Err(_) => panic!("not ASCII"),
    }
}

/// The parts as the general parser hands them on.
fn script(parts: Parts, includes: &[Arc<Path>]) -> Script {
    let count = parts.files.len();
    let mut script = Script {
        inputs: (parts.files.into_iter())
            .map(|file| ScriptInput {
                path: file.name.into(),
                quoted: file.quoted,
                include: file.include.map(|number| includes[number].clone()),
                as_needed: file.as_needed,
                group: file.group,
                binary: false,
                search_dirs: file.dirs,
            })
            .collect(),
        input_command_ends: vec![0; count],
        search_dirs: parts.dirs.into_iter().map(PathBuf::from).collect(),
        output_arch: parts.arch.then(|| ARCH_NAME.to_owned()),
        input_target: parts.target.then_some(false),
        ..Default::default()
    };
    for Format { files, others } in parts.formats {
        let mut names = vec![FORMAT_NAME.into()];
        let mut constraint = FORMAT_NAME.to_owned();
        if let Some((big, little)) = others {
            if big != FORMAT_NAME || little != FORMAT_NAME {
                constraint = [FORMAT_NAME, &big, &little].join(",");
            }
            names.push(big.into());
            names.push(little.into());
        }
        script.target_constraints.push(constraint);
        script.output_formats.push(OutputFormatEvent { before_input: files, format: OutputFormat { names } });
    }
    script
}
