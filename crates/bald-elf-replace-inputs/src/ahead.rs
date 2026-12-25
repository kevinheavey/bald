//! What the shared libraries ahead of an archive define: an archive's
//! member is not selected for a name a library before it has.
use crate::Shelf;
use bald_args_common::{Input, InputKind};
use bald_elf_replace_elf::Elf;
use bald_elf_replace_index::name_hash;
use bald_elf_types::{ET_DYN, SHN_UNDEF, SHT_DYNSYM, STB_LOCAL};
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicUsize, Ordering};

/// An input that the command line asks for by name (`-l`) or by its path, where it does, and whether under `--as-needed`.
struct Asked {
    name: Result<String, String>,
    place: usize,
    as_needed: bool,
}
impl Asked {
    /// Whether this may be the file called `file` at `path`, in its stable form.
    fn finds(&self, path: &str, file: &str) -> bool {
        self.name.as_ref().map_or_else(|given| given == path, |name| found_as(name, file))
    }
}

/// The libraries the command line asks for, told by the relink (`note`): `Shelf::order` has only the inputs given by
/// path, and not how. Of those, the ones that may be shared libraries are here too.
static LIBRARIES: bald_par::Mutex<Vec<Asked>> = bald_par::Mutex::new(Vec::new());
/// Where the first input is that is not a file given by its path, or that `--start-lib` precedes.
static FIRST_OTHER: AtomicUsize = AtomicUsize::new(0);

pub fn note(inputs: &[Input<'_>]) {
    let named = inputs.iter().enumerate().filter_map(|(place, input)| {
        let name = match &input.kind {
            InputKind::Lib(name) => Ok(name.clone()),
            InputKind::File(path) if path.contains(".so") => Err(bald_elf_replace_old::stable(path)),
            InputKind::File(_) | InputKind::NativeFile(_) | InputKind::ScriptFile(_) | InputKind::Framework(_) => {
                return None;
            }
        };
        Some(Asked { name, place, as_needed: input.as_needed })
    });
    let named: Vec<_> = named.collect();
    let other = inputs.iter().position(|input| input.lazy || !matches!(input.kind, InputKind::File(_)));
    FIRST_OTHER.store(other.unwrap_or(inputs.len()), Ordering::Relaxed);
    LIBRARIES.with(move |libraries| *libraries = named);
}

/// Whether a search for the library `name` may find the file called `file`:
/// `-lc` finds `libc.so`, a script that names `libc.so.6`.
fn found_as(name: &str, file: &str) -> bool {
    if let Some(exact) = name.strip_prefix(':') {
        return exact == file;
    }
    let rest = file.strip_prefix("lib").and_then(|file| file.strip_prefix(name));
    rest.is_some_and(|rest| rest == ".a" || rest == ".so" || rest.starts_with(".so."))
}

impl Shelf<'_, '_, '_> {
    /// Where the command line first has the input at `path`, if it is told.
    pub fn place(&self, path: &str) -> Option<usize> {
        let file = path.rsplit('/').next().unwrap_or(path);
        let stable = bald_elf_replace_old::stable(path);
        let by_path = self.order.get(&stable).copied();
        let by_name =
            LIBRARIES.with(|asked| asked.iter().find(|asked| asked.finds(&stable, file)).map(|asked| asked.place));
        by_path.into_iter().chain(by_name).min()
    }
    /// Whether the command line asks for the library at `path`, and never under `--as-needed`. (A linker script that
    /// it asks for so may still name the library under `AS_NEEDED`.)
    pub fn asked_outright(&self, path: &str) -> bool {
        let (stable, file) = (bald_elf_replace_old::stable(path), path.rsplit('/').next().unwrap_or(path));
        LIBRARIES.with(|asked| {
            let mut found = asked.iter().filter(|asked| asked.finds(&stable, file)).peekable();
            found.peek().is_some() && found.all(|asked| !asked.as_needed)
        })
    }

    /// `archives` in the order the link has them, each with its place. One whose place is not told is taken to be as
    /// early as it can: a linker script names it (`libgcc_s.so` does `libgcc.a`), and so it comes no sooner than the
    /// first input that is neither an object nor an archive.
    pub fn in_order<'p>(&self, archives: impl Iterator<Item = &'p str>) -> Vec<(usize, &'p str)> {
        let script = std::cell::LazyCell::new(|| {
            let recorded = self.loaded.index.iter().filter(|(_, e)| e.nsyms == 0 && e.patch().starts_with(b"BELFAR"));
            let paths = recorded.filter_map(|(path, _)| std::str::from_utf8(path).ok());
            let archives: FxHashSet<String> = paths.map(bald_elf_replace_old::stable).collect();
            let given = self.order.iter().filter(|(path, _)| !path.ends_with(".o") && !archives.contains(*path));
            given.map(|(_, &at)| at).min().unwrap_or(usize::MAX).min(FIRST_OTHER.load(Ordering::Relaxed))
        });
        let place = |path| self.place(path).map_or_else(|| (*script, false, path), |at| (at, true, path));
        let mut placed: Vec<_> = archives.map(place).collect();
        placed.sort_unstable();
        placed.into_iter().map(|(at, _, path)| (at, path)).collect()
    }

    /// The names (by the index's hash) the shared libraries define that may
    /// come before the last of `archives`. A library or an archive the
    /// command line does not say the place of may.
    pub(crate) fn settled_ahead<'p>(
        &self,
        par: &bald_par::Par,
        archives: impl Iterator<Item = &'p str>,
    ) -> Result<FxHashSet<u64>, String> {
        let paths: FxHashSet<&str> = archives.collect();
        let last = paths.into_iter().map(|path| self.place(path).unwrap_or(usize::MAX)).max().unwrap_or(0);
        let mut settled = FxHashSet::default();
        for (path, data) in self.others.all(par)? {
            let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
            if data.get(16..18) != Some(&ET_DYN.to_le_bytes()[..]) || self.place(path).is_some_and(|at| at > last) {
                continue;
            }
            let unreadable = || format!("{path} has dynamic symbols a patch cannot read");
            let elf = Elf::parse(data).ok_or_else(unreadable)?;
            let Some(table) = elf.sections.iter().position(|section| section.kind == SHT_DYNSYM) else { continue };
            for symbol in elf.symbols(par, table).ok_or_else(unreadable)? {
                if symbol.binding() != STB_LOCAL && symbol.shndx != u32::from(SHN_UNDEF) {
                    settled.insert(name_hash(elf.symbol_name(table, symbol).ok_or_else(unreadable)?));
                }
            }
        }
        Ok(settled)
    }
}

#[cfg(test)]
mod tests {
    use super::found_as;

    #[test]
    fn a_library_is_found_by_the_name_it_is_searched_by() {
        assert!(found_as("c", "libc.so.6") && found_as("c", "libc.a") && found_as(":odd.so", "odd.so"));
        assert!(!found_as("c", "libcrypt.so.1") && !found_as("c", "c.so") && !found_as(":c", "libc.so"));
    }
}
