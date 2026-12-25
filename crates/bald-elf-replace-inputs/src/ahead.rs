//! What the shared libraries ahead of an archive define: an archive's
//! member is not selected for a name a library before it has.
use crate::Shelf;
use bald_args_common::{Input, InputKind};
use bald_elf_replace_elf::Elf;
use bald_elf_replace_index::name_hash;
use bald_elf_types::{ET_DYN, SHN_UNDEF, SHT_DYNSYM, STB_LOCAL};
use rustc_hash::FxHashSet;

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

/// The names that `--defsym` defines, told with them.
static ASSIGNED: bald_par::Mutex<Vec<Vec<u8>>> = bald_par::Mutex::new(Vec::new());

pub fn note(inputs: &[Input<'_>], assigned: &[Vec<u8>]) {
    let assigned = assigned.to_vec();
    ASSIGNED.with(move |names| *names = assigned);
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
    /// The names (by the index's hash) the shared libraries define that may
    /// come before the last of `archives`. A library or an archive the
    /// command line does not say the place of may. To LLD every library
    /// counts: one behind the archive takes the name from it if no object
    /// ahead of the library asked, which the caller does not follow.
    pub(crate) fn settled_ahead<'p>(
        &self,
        par: &bald_par::Par,
        archives: impl Iterator<Item = &'p str>,
    ) -> Result<FxHashSet<u64>, String> {
        let paths: FxHashSet<&str> = archives.collect();
        let last = paths.into_iter().map(|path| self.place(path).unwrap_or(usize::MAX)).max().unwrap_or(0);
        let counts = |path: &str| self.context.lld() || self.place(path).is_none_or(|at| at <= last);
        self.defined_by_libraries(par, counts, name_hash)
    }
    /// The names that `--defsym` defines, for which GNU ld may load no archive member. LLD does.
    pub fn assigned(&self) -> Vec<Vec<u8>> {
        if self.context.lld() { Vec::new() } else { ASSIGNED.with(|names| names.clone()) }
    }
    /// The names, as `key` gives them, that any shared library of the link defines, or `--defsym` if that counts.
    pub fn library_names<K: Eq + std::hash::Hash>(
        &self,
        par: &bald_par::Par,
        key: impl Fn(&[u8]) -> K,
    ) -> Result<FxHashSet<K>, String> {
        self.defined_by_libraries(par, |_| true, key)
    }
    fn defined_by_libraries<K: Eq + std::hash::Hash>(
        &self,
        par: &bald_par::Par,
        counts: impl Fn(&str) -> bool,
        key: impl Fn(&[u8]) -> K,
    ) -> Result<FxHashSet<K>, String> {
        let mut settled = FxHashSet::default();
        settled.extend(self.assigned().iter().map(|name| key(name)));
        for (path, data) in self.others.all(par)? {
            let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
            if data.get(16..18) != Some(&ET_DYN.to_le_bytes()[..]) || !counts(path) {
                continue;
            }
            let unreadable = || format!("{path} has dynamic symbols a patch cannot read");
            let elf = Elf::parse(data).ok_or_else(unreadable)?;
            let Some(table) = elf.sections.iter().position(|section| section.kind == SHT_DYNSYM) else { continue };
            for symbol in elf.symbols(par, table).ok_or_else(unreadable)? {
                if symbol.binding() != STB_LOCAL && symbol.shndx != u32::from(SHN_UNDEF) {
                    settled.insert(key(elf.symbol_name(table, symbol).ok_or_else(unreadable)?));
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
