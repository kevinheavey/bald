//! When a link comes to an archive, as far as the command line and the linker scripts tell.
use bald_args_common::{Input, InputKind};
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use std::sync::atomic::{AtomicUsize, Ordering};

/// An input that the command line gives and that can be an archive.
struct Given {
    /// The name that `-l` has, or the path.
    name: String,
    /// The path as `stable` has it, told once: it is compared with every archive's.
    key: String,
    searched: bool,
    at: usize,
    grouped: bool,
}

/// Told by the relink (`note`).
static GIVEN: bald_par::Mutex<Vec<Given>> = bald_par::Mutex::new(Vec::new());
/// The first input that is searched for, or loaded when asked. Those before it are files, one of which can be a script.
static SEARCHED: AtomicUsize = AtomicUsize::new(0);

pub fn note(inputs: &[Input<'_>]) {
    let given = inputs.iter().enumerate().filter_map(|(at, input)| {
        let (name, searched) = match &input.kind {
            InputKind::Lib(name) => (name.clone(), true),
            InputKind::File(path) if !path.ends_with(".o") => (path.to_string(), false),
            InputKind::File(_) | InputKind::NativeFile(_) | InputKind::ScriptFile(_) | InputKind::Framework(_) => {
                return None;
            }
        };
        Some(Given {
            key: if searched { String::new() } else { stable(&name) },
            name,
            searched,
            at,
            grouped: input.group != 0,
        })
    });
    let given: Vec<_> = given.collect();
    GIVEN.with(move |told| *told = given);
    let file = |input: &Input<'_>| matches!(input.kind, InputKind::File(_)) && !input.lazy;
    let first = inputs.iter().position(|input| !file(input)).unwrap_or(inputs.len());
    // (The inputs that a `-T` script names may be ahead of all.)
    let script = inputs.iter().any(|input| matches!(input.kind, InputKind::ScriptFile(_)));
    SEARCHED.store(if script { 0 } else { first }, Ordering::Relaxed);
}

/// The linker scripts among the inputs, which can name more inputs.
pub struct Scripts<'a> {
    /// No input that only a script names is ahead of this place.
    first: usize,
    texts: Vec<&'a [u8]>,
}

impl<'a> Scripts<'a> {
    pub fn read(par: &bald_par::Par, shelf: &'a Shelf<'_, '_, '_>) -> Result<Self, String> {
        let mut scripts = Self { first: SEARCHED.load(Ordering::Relaxed), texts: Vec::new() };
        for (path, data) in shelf.others.all(par)? {
            let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
            if !data.starts_with(b"\x7fELF") && !data.starts_with(b"!<") {
                scripts.first = scripts.first.min(shelf.place(path).unwrap_or(usize::MAX));
                scripts.texts.push(data);
            }
        }
        Ok(scripts)
    }
    /// The first place that the archive at `path` can have.
    pub fn earliest(&self, shelf: &Shelf<'_, '_, '_>, path: &str) -> usize {
        // (A script can name an archive that the command line also has, further on.)
        match shelf.place(path) {
            Some(at) if self.names(path) => at.min(self.first),
            Some(at) => at,
            None => self.first,
        }
    }
    /// Whether only the command line tells the place of the archive at `path`. One that a script names can be behind
    /// others that it names, too.
    pub fn certain(&self, shelf: &Shelf<'_, '_, '_>, path: &str) -> bool {
        shelf.place(path).is_some() && !self.names(path)
    }
    /// Whether a script may name the archive or the library at `path`.
    pub fn names(&self, path: &str) -> bool {
        let file = path.rsplit('/').next().unwrap_or(path);
        let ending = |name: &str| name.find(".so").or_else(|| name.strip_suffix(".a").map(str::len));
        let library = file.strip_prefix("lib").and_then(|name| name.get(..ending(name)?));
        let searched = library.map(|name| format!("-l{name}"));
        // (`-lgcc` is not `-lgcc_s`.)
        let ends = |byte: &u8| !byte.is_ascii_alphanumeric() && !b"_-+.".contains(byte);
        self.texts.iter().any(|text| {
            memchr::memmem::find(text, file.as_bytes()).is_some()
                || searched.as_ref().is_some_and(|name| {
                    let mut found = memchr::memmem::find_iter(text, name.as_bytes());
                    found.any(|at| text.get(at + name.len()).is_none_or(ends))
                })
        })
    }
    /// The place of the archive at `path`, if the link looks through it there and never again.
    pub fn once(&self, path: &str) -> Option<usize> {
        let file = path.rsplit('/').next().unwrap_or(path);
        let library = file.strip_prefix("lib").and_then(|name| name.strip_suffix(".a"));
        if self.names(path) {
            return None;
        }
        let key = stable(path);
        let is = |given: &&Given| match (given.searched, given.name.strip_prefix(':')) {
            (true, Some(exact)) => exact == file,
            (true, None) => Some(given.name.as_str()) == library,
            (false, _) => given.key == key,
        };
        GIVEN.with(|given| {
            let mut places = given.iter().filter(is);
            places.next().filter(|one| !one.grouped && places.next().is_none()).map(|one| one.at)
        })
    }
}
