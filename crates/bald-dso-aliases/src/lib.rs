use bald_dso_definitions::DsoSym;
use bald_dynamic::SharedObject;
use bald_elf_types::STT_OBJECT;
use bald_par::{Once, Par};
use rustc_hash::FxHashMap;

type Alias<'link> = (&'link [u8], &'link DsoSym<'link>);
type Index<'link> = FxHashMap<(u16, u64), Alias<'link>>;

#[derive(Default)]
pub struct StrongAliases<'link> {
    libraries: Once<Box<[Once<Index<'link>>]>>,
}

impl<'link> StrongAliases<'link> {
    /// Equal values in different sections are not aliases. Strong names of
    /// larger size, then later dynsym position, take GNU's weakdef precedence.
    pub fn find(
        &self,
        par: &Par,
        dsos: &[SharedObject<'link>],
        provider: usize,
        symbol: &DsoSym<'link>,
    ) -> Option<Alias<'link>> {
        if !symbol.weak || symbol.sym_type != STT_OBJECT || symbol.is_absolute() || symbol.is_common() {
            return None;
        }
        let source = dsos.get(provider)?;
        let count = dsos.len();
        let libraries = self.libraries.get_or_init(|| (0..count).map(|_| Once::new()).collect());
        let cell = libraries.get(provider)?;
        if cell.get().is_none() {
            // A walk first fills the library's records, in parallel: here,
            // since the cell's initializer (which others wait on) cannot.
            let _ = source.defs.iter(par);
        }
        let index = cell.get_or_init(|| {
            let mut index = Index::default();
            for (&name, &candidate) in source.defs.iter_serial() {
                let lookup_key = candidate.version.is_some_and(|version| {
                    name.len() > version.len()
                        && name[name.len() - version.len() - 1] == b'@'
                        && name[name.len() - version.len()..] == *version
                });
                if candidate.weak
                    || candidate.sym_type != STT_OBJECT
                    || lookup_key
                    || candidate.is_absolute()
                    || candidate.is_common()
                {
                    continue;
                }
                let alias = index.entry(candidate.location()).or_insert((name, candidate));
                if (candidate.size, source.definition_index(candidate))
                    > (alias.1.size, source.definition_index(alias.1))
                {
                    *alias = (name, candidate);
                }
            }
            index
        });
        index.get(&symbol.location()).copied()
    }
}
