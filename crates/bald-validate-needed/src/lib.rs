//! Find the x86-64 libraries that a link only needs through others, as GNU ld does. A capture looks at
//! the same files as a replay with the Lean linker, whose `LinkReferenceNeeded` has the rules.
#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};
use std::io;
use std::path::{Path, PathBuf};

/// Searched last, below the sysroot.
const DIRECTORIES: [&str; 9] = [
    "/usr/local/lib/x86_64-linux-gnu",
    "/lib/x86_64-linux-gnu",
    "/usr/lib/x86_64-linux-gnu",
    "/usr/local/lib64",
    "/lib64",
    "/usr/lib64",
    "/usr/local/lib",
    "/lib",
    "/usr/lib",
];

struct Library {
    /// The directory of the file, which `$ORIGIN` stands for.
    origin: PathBuf,
    soname: Option<String>,
    needed: Vec<String>,
    runpath: Option<String>,
}

fn number(bytes: &[u8], at: usize, size: usize) -> Option<usize> {
    let field = bytes.get(at..at.checked_add(size)?)?;
    usize::try_from(field.iter().rev().fold(0, |n, &byte| n << 8 | u64::from(byte))).ok()
}

impl Library {
    /// `None` for anything but a shared object that a replay would read.
    fn read(path: &Path, bytes: &[u8]) -> Option<Self> {
        if !bytes.starts_with(b"\x7fELF\x02\x01") || number(bytes, 16, 2)? != 3 || number(bytes, 18, 2)? != 62 {
            return None;
        }
        let (table, count) = (number(bytes, 40, 8)?, number(bytes, 60, 2)?);
        // The type, place, size and string table of a section.
        let section = |i: usize| {
            let at = table.checked_add(i.checked_mul(64)?)?;
            let field = |offset, size| number(bytes, at.checked_add(offset)?, size);
            Some((field(4, 4)?, field(24, 8)?, field(32, 8)?, field(40, 4)?))
        };
        let (_, start, size, link) = (0..count).filter_map(section).find(|s| s.0 == 6)?;
        let (_, strings, length, _) = section(link)?;
        let names = bytes.get(strings..strings.checked_add(length)?)?;
        let text = |at: usize| {
            let name = names.get(at..)?.split(|&byte| byte == 0).next()?;
            String::from_utf8(name.to_vec()).ok()
        };
        let mut library = Self { origin: path.parent()?.to_owned(), soname: None, needed: Vec::new(), runpath: None };
        let mut legacy = None;
        for row in bytes.get(start..start.checked_add(size)?)?.as_chunks::<16>().0 {
            let value = number(row, 8, 8)?;
            match number(row, 0, 8)? {
                0 => break,
                1 => library.needed.push(text(value)?),
                14 => library.soname = Some(text(value)?),
                15 if legacy.is_none() => legacy = Some(text(value)?),
                29 if library.runpath.is_none() => library.runpath = Some(text(value)?),
                0x6fff_fffb if value & 0x0800_0000 != 0 => return None,
                _ => {}
            }
        }
        library.runpath = library.runpath.or(legacy);
        Some(library)
    }

    /// Where the library that this one needs can be, the best place first.
    fn places(&self, search: &Search<'_>, name: &str) -> Vec<PathBuf> {
        if name.starts_with('/') {
            return vec![name.into()];
        }
        fn split(path: &str) -> impl Iterator<Item = &str> {
            path.split(':').filter(move |_| !path.is_empty())
        }
        let links = search.links.iter().flat_map(|path| split(path)).map(|dir| ("", dir));
        let runs = search.runs.iter().copied().chain(self.runpath.as_deref()).flat_map(split);
        let runs = runs.map(|dir| (if dir.starts_with('/') { search.sysroot } else { "" }, dir));
        let listed = links.chain(runs).map(|(root, dir)| {
            let part = |part: &str| match part {
                "$ORIGIN" | "${ORIGIN}" => self.origin.display().to_string(),
                "$LIB" | "${LIB}" => "lib64".to_owned(),
                _ => part.to_owned(),
            };
            PathBuf::from(format!("{root}{}", dir.split('/').map(part).collect::<Vec<_>>().join("/")))
        });
        let usual = DIRECTORIES.iter().map(|dir| PathBuf::from(format!("{}{dir}", search.sysroot)));
        listed.chain(usual).map(|dir| dir.join(name)).collect()
    }
}

/// What the command says about the search.
#[derive(Default)]
struct Search<'a> {
    shared: bool,
    sysroot: &'a str,
    links: Vec<&'a str>,
    runs: Vec<&'a str>,
}

impl<'a> Search<'a> {
    fn read(words: &'a [String]) -> Self {
        let mut search = Self::default();
        let mut words = words.iter();
        while let Some(word) = words.next() {
            let Some(option) = word.strip_prefix("--").or_else(|| word.strip_prefix('-')) else { continue };
            let (name, joined) = option.split_once('=').map_or((option, None), |(name, value)| (name, Some(value)));
            let mut value = || joined.or_else(|| words.next().map(String::as_str)).unwrap_or("");
            match name {
                "shared" | "Bshareable" => search.shared = true,
                "pie" | "pic-executable" | "no-pie" => search.shared = false,
                "sysroot" => search.sysroot = value().trim_end_matches('/'),
                "rpath-link" => search.links.push(value()),
                "rpath" => search.runs.push(value()),
                _ => {}
            }
        }
        search
    }
}

/// Look up each library that the shared objects among these inputs need, directly or through others.
/// GNU ld does so for a program only.
pub fn follow<'a>(
    cwd: &Path,
    words: &[String],
    inputs: impl Iterator<Item = (&'a Path, &'a [u8])>,
    mut read: impl FnMut(&Path) -> io::Result<Vec<u8>>,
) -> io::Result<()> {
    let search = Search::read(words);
    if search.shared {
        return Ok(());
    }
    let mut known = BTreeSet::new();
    let mut queue = VecDeque::new();
    for (path, bytes) in inputs {
        if let Some(library) = Library::read(path, bytes) {
            let file = path.file_name().map(|name| name.to_string_lossy().into_owned());
            known.extend(library.soname.clone().or(file));
            queue.push_back(library);
        }
    }
    // Places without a usable file, which another library can lead to again.
    let mut misses = BTreeSet::new();
    while let Some(library) = queue.pop_front() {
        for name in &library.needed {
            if known.contains(name) {
                continue;
            }
            for place in library.places(&search, name) {
                let path = cwd.join(place);
                if misses.contains(&path) {
                    continue;
                }
                let bytes = match read(&path) {
                    Ok(bytes) => bytes,
                    Err(error) if error.kind() == io::ErrorKind::NotFound => Vec::new(),
                    Err(error) => return Err(io::Error::other(format!("{}: {error}", path.display()))),
                };
                if let Some(found) = Library::read(&path, &bytes) {
                    known.insert(name.clone());
                    queue.push_back(found);
                    break;
                }
                misses.insert(path);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
