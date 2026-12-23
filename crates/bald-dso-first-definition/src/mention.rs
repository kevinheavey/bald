//! The first library whose definition of a name, or else whose typed
//! reference to it, describes the import.
use crate::FirstDefinitions;
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_elf_types::STT_NOTYPE;
use rustc_hash::FxHashMap;

pub struct FirstMentions<'a, 'link> {
    definitions: FirstDefinitions<'a, 'link>,
    /// The first library with a typed reference to each name, gathered when
    /// a name has no definition; `None` where few questions need it.
    typed: Option<bald_par::Once<FxHashMap<&'link [u8], usize>>>,
}

impl<'a, 'link> FirstMentions<'a, 'link> {
    /// For about `names` questions about `dsos`, with `references` if a
    /// reference can answer.
    pub fn new(par: &bald_par::Par, dsos: Vec<&'a SharedObject<'link>>, names: usize, references: bool) -> Self {
        let count = if references { dsos.iter().map(|dso| dso.refs.len()).sum() } else { 0 };
        let typed = (names.saturating_mul(count) >= 1 << 24).then(bald_par::Once::new);
        Self { definitions: FirstDefinitions::new(par, dsos, names), typed }
    }

    /// How many leading libraries a search for `name` may skip: those before
    /// the first mention, or 0 where a search is as cheap as knowing.
    pub fn skip(&self, name: &[u8]) -> usize {
        if !self.definitions.is_indexed() && self.typed.is_none() {
            return 0;
        }
        if let Some((at, _)) = self.definitions.get(name) {
            return at;
        }
        let Some(typed) = &self.typed else { return 0 };
        let dsos = || self.definitions.libraries();
        let first = typed.get_or_init(|| {
            let mut first = FxHashMap::default();
            for (at, dso) in dsos().enumerate() {
                for reference in &dso.refs {
                    if reference.kind != DsoRefKind::Needed && reference.sym_type != STT_NOTYPE {
                        first.entry(reference.name).or_insert(at);
                    }
                }
            }
            first
        });
        first.get(name).copied().unwrap_or_else(|| dsos().count())
    }
}
