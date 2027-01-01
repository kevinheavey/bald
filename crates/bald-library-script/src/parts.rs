//! What a library script asks for, collected from its parts.
use crate::{Gather, Item, Word};
use bald_failure::Failure;

/// A file that INPUT or GROUP names.
pub struct File {
    pub name: String,
    pub quoted: bool,
    pub as_needed: bool,
    /// The number of the GROUP that lists it, from one. Zero for INPUT.
    pub group: u32,
    /// How many directories the script named before.
    pub dirs: usize,
    /// The number of the INCLUDE whose file names it.
    pub include: Option<usize>,
}

/// OUTPUT_FORMAT for x86-64.
pub struct Format {
    /// How many files the script named before.
    pub files: usize,
    /// The names for big and little endian, if it has three.
    pub others: Option<(String, String)>,
}

#[derive(Default)]
pub struct Parts {
    pub files: Vec<File>,
    pub dirs: Vec<String>,
    pub formats: Vec<Format>,
    pub arch: bool,
    pub target: bool,
    groups: u32,
}

impl Parts {
    /// Take a part of `text`, the file of this INCLUDE. None if a name is not
    /// UTF-8, or after 2^32 - 1 groups.
    pub fn take(&mut self, include: Option<usize>, text: &[u8], item: Item) -> Result<(), Failure> {
        match item {
            Item::Group => self.groups = self.groups.checked_add(1).ok_or(Failure::DoesNotFit)?,
            Item::File(entry) => {
                let name = spell(text, entry.name).ok_or(Failure::Malformed)?;
                self.files.push(File {
                    name,
                    quoted: entry.quoted,
                    as_needed: entry.as_needed,
                    group: if entry.grouped { self.groups } else { 0 },
                    dirs: self.dirs.len(),
                    include,
                });
            }
            Item::Format(others) => {
                let others = match others {
                    Some((big, little)) => Some((
                        spell(text, big).ok_or(Failure::Malformed)?,
                        spell(text, little).ok_or(Failure::Malformed)?,
                    )),
                    None => None,
                };
                self.formats.push(Format { files: self.files.len(), others });
            }
            Item::Arch => self.arch = true,
            Item::Target => self.target = true,
            Item::Dir(dir) => self.dirs.push(spell(text, dir).ok_or(Failure::Malformed)?),
            Item::Include(_) => {}
        }
        Ok(())
    }
}

/// Where INCLUDE finds its files.
pub trait Files {
    /// Look in this directory of a SEARCH_DIR, too, from now on.
    fn add(&mut self, dir: &str);
    /// Read the first file with this name.
    fn open(&mut self, name: &str) -> Option<Vec<u8>>;
}

/// Collects the parts of a script and of the files that it includes.
pub struct Reader<F> {
    pub parts: Parts,
    pub files: F,
    /// How many files were included.
    included: usize,
}

impl<F: Files> Reader<F> {
    pub fn new(files: F) -> Self {
        Self { parts: Parts::default(), files, included: 0 }
    }
}

impl<F: Files> Gather for Reader<F> {
    /// The number of an INCLUDE, from zero.
    type Source = usize;

    fn take(&mut self, include: Option<&usize>, text: &[u8], item: Item) -> Result<(), Failure> {
        if let Item::Dir(dir) = item {
            self.files.add(&spell(text, dir).ok_or(Failure::Malformed)?);
        }
        self.parts.take(include.copied(), text, item)
    }

    fn include(&mut self, text: &[u8], name: Word) -> Option<(Vec<u8>, usize)> {
        let inner = self.files.open(&spell(text, name)?)?;
        let number = self.included;
        self.included = number.checked_add(1)?;
        Some((inner, number))
    }
}

/// The text of a word.
fn spell(text: &[u8], word: Word) -> Option<String> {
    match std::str::from_utf8(&text[word.start..word.end]) {
        Ok(name) => Some(name.into()),
        Err(_) => None,
    }
}
