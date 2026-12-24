//! What the shared libraries ahead of an archive define: an archive's
//! member is not selected for a name a library before it has.
use crate::Shelf;
use bald_args_common::{Input, InputKind};
use bald_elf_replace_elf::Elf;
use bald_elf_replace_index::name_hash;
use bald_elf_types::{ET_DYN, SHN_UNDEF, SHT_DYNSYM, STB_LOCAL};
use rustc_hash::FxHashSet;

/// Where the command line first asks for each library by name (`-l`), told
/// by the relink (`note`): `Shelf::order` has only the inputs given by path.
static LIBRARIES: bald_par::Mutex<Vec<(String, usize)>> = bald_par::Mutex::new(Vec::new());
/// The inputs that a link takes whether anything asks for them or not, not
/// being given under `--as-needed`: by name, and by path.
static TAKEN: bald_par::Mutex<(Vec<String>, Vec<String>)> = bald_par::Mutex::new((Vec::new(), Vec::new()));

pub fn note(inputs: &[Input<'_>]) {
    let named = inputs.iter().enumerate().filter_map(|(at, input)| match &input.kind {
        InputKind::Lib(name) => Some((name.clone(), at)),
        InputKind::File(_) | InputKind::NativeFile(_) | InputKind::ScriptFile(_) | InputKind::Framework(_) => None,
    });
    let named: Vec<_> = named.collect();
    LIBRARIES.with(move |libraries| *libraries = named);
    let (mut names, mut paths) = (Vec::new(), Vec::new());
    for input in inputs.iter().filter(|input| !input.as_needed) {
        match &input.kind {
            InputKind::Lib(name) => names.push(name.clone()),
            InputKind::File(path) => paths.push(path.to_string()),
            InputKind::NativeFile(_) | InputKind::ScriptFile(_) | InputKind::Framework(_) => {}
        }
    }
    TAKEN.with(move |taken| *taken = (names, paths));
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
        let by_path = self.order.get(&bald_elf_replace_old::stable(path)).copied();
        let by_name = LIBRARIES
            .with(|libraries| libraries.iter().find(|(name, _)| found_as(name, file)).map(|&(_, place)| place));
        by_path.into_iter().chain(by_name).min()
    }
    /// Whether the link takes the library at `path` only if something asks for it, as far as is told.
    pub fn as_needed(&self, path: &str) -> bool {
        let file = path.rsplit('/').next().unwrap_or(path);
        !TAKEN.with(|(names, paths)| {
            names.iter().any(|name| found_as(name, file)) || paths.iter().any(|given| given == path)
        })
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
