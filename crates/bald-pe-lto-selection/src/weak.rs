use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId,
};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Default)]
pub struct Selection {
    msvc_weak: bool,
    losers: FxHashMap<usize, Vec<(usize, usize)>>,
    commons: FxHashMap<usize, Vec<usize>>,
    pub duplicates: Vec<bald_pe_warning::Warning>,
}
impl Selection {
    pub fn msvc(msvc_weak: bool) -> Self {
        Self { msvc_weak, ..Self::default() }
    }

    pub fn apply(&mut self, object: &mut CoffObject<'_>) {
        if let Some(commons) = self.commons.get(&(object.data.as_ptr() as usize)) {
            for &index in commons {
                // A real IR weak definition replaces tentative native storage.
                // Retain the name as an undefined reference to the winner.
                object.symbols.change()[index].value = 0;
            }
        }
        if let Some(losers) = self.losers.get(&(object.data.as_ptr() as usize)) {
            for &(alias, target) in losers {
                object.symbols.change()[alias].storage_class = IMAGE_SYM_CLASS_EXTERNAL;
                object.symbols.change()[alias].section_number = 0;
                object.symbols.change()[alias].value = 0;
                // The target may be a function in its own right, which an
                // `alias` attribute gave the lost name as well. Only a
                // fallback the compiler made for the alias goes with it.
                if !object.symbol_name(&object.symbols.at(target)).starts_with(b".weak.") {
                    continue;
                }
                object.symbols.change()[target].storage_class = IMAGE_SYM_CLASS_STATIC;
                let section = object.symbols.at(target).section_number;
                if section > 0
                    && object.sections[section as usize - 1].characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT
                        != 0
                {
                    object.selected_comdats.resize(object.sections.len(), None);
                    object.selected_comdats[section as usize - 1] = Some(false);
                }
            }
        }
    }
    /// The bitcode aliases that lost names gave way to, by whether they are
    /// left. One goes with its target's COMDAT: clang makes a class's `??_E`
    /// an alias of `??_G`, whose native copy may win. If none is left, the
    /// native default stands.
    pub fn restore<'a>(&mut self, native: &[&CoffObject<'_>], aliases: impl Iterator<Item = (&'a [u8], bool)>) {
        let mut left = FxHashMap::default();
        for (name, kept) in aliases {
            *left.entry(name).or_default() |= kept;
        }
        if left.values().all(|&kept| kept) {
            return;
        }
        for object in native {
            if let Some(losers) = self.losers.get_mut(&(object.data.as_ptr() as usize)) {
                losers.retain(|&(alias, target)| {
                    left.get(object.symbol_name(&object.symbols.at(alias))) != Some(&false)
                        || object.symbol_name(&object.symbols.at(target)).starts_with(b".weak.")
                });
            }
        }
    }
    /// Whether [`Self::apply`] changes no object.
    pub fn is_empty(&self) -> bool {
        self.losers.is_empty() && self.commons.is_empty()
    }
    pub fn has_losers(&self) -> bool {
        !self.losers.is_empty()
    }
    pub fn select(
        &mut self,
        native: &[&CoffObject<'_>],
        bindings: &bald_pe_lto_support::symbols::Bindings,
        positions: &[usize],
    ) -> Vec<(usize, Vec<u8>)> {
        self.losers.clear();
        self.commons.clear();
        self.duplicates.clear();
        #[derive(PartialEq)]
        enum Target<'a> {
            External(&'a [u8]),
            /// The object, and the symbol in it.
            Local(usize, usize),
        }
        let mut first = FxHashMap::default();
        let mut earlier_strong = FxHashSet::default();
        let (weak, ir_strong) = (&bindings.weak, &bindings.strong);
        let names: FxHashSet<_> = weak
            .iter()
            .flat_map(|names| names.iter().map(Vec::as_slice))
            .chain(bindings.definition_positions.keys().map(Vec::as_slice))
            .collect();
        let mut strong = FxHashSet::default();
        for (native_index, object) in native.iter().enumerate() {
            earlier_strong.extend(
                object
                    .symbols
                    .iter()
                    .filter(|symbol| {
                        symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                            && (symbol.section_number > 0
                                || symbol.section_number == IMAGE_SYM_ABSOLUTE
                                || symbol.common_size().is_some())
                    })
                    .map(|symbol| object.symbol_name(&symbol))
                    .filter(|name| names.contains(*name)),
            );
            for (index, symbol) in object.symbols.iter().enumerate() {
                let name = object.symbol_name(&symbol);
                if !names.contains(name) {
                    continue;
                }
                if symbol.common_size().is_some() && bindings.weak_winners.contains_key(name) {
                    self.commons.entry(object.data.as_ptr() as usize).or_default().push(index);
                }
                if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0 {
                    strong.insert(name);
                } else if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL
                    && let Some((target, search)) = object.weak_external(SymbolId::from_usize_unchecked(index))
                    // A fallback index past the table is left to native
                    // resolution, which reports it.
                    && let Some(fallback) = object.symbols.get(target.index())
                    // An optional native declaration may use absolute zero
                    // as its fallback; a real IR weak definition replaces it.
                    && (fallback.section_number > 0
                        || fallback.section_number == IMAGE_SYM_ABSOLUTE && fallback.value == 0)
                {
                    let Some(&defined_at) = bindings.definition_positions.get(name) else { continue };
                    let target_name = if fallback.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
                        Target::External(object.symbol_name(&fallback))
                    } else {
                        Target::Local(native_index, target.index())
                    };
                    if let Some(previous) = first.get_mut(name) {
                        if bald_coff_types::conflicting_weak_default(previous, (target_name, search), self.msvc_weak)
                            && !earlier_strong.contains(name)
                            && defined_at >= positions[native_index]
                        {
                            self.duplicates.push(bald_pe_warning::Warning::DuplicateWeak {
                                symbol: String::from_utf8_lossy(name).into_owned(),
                                file: object.name.to_string(),
                            });
                        }
                    } else {
                        first.insert(name, (target_name, search));
                    }
                    self.losers.entry(object.data.as_ptr() as usize).or_default().push((index, target.index()));
                }
            }
        }
        let strong = &strong;
        weak.iter()
            .enumerate()
            .flat_map(|(module, names)| {
                names
                    .iter()
                    .filter(move |name| {
                        strong.contains(name.as_slice())
                            || ir_strong.contains(name.as_slice())
                            || bindings.weak_winners.get(name.as_slice()) != Some(&module)
                    })
                    .map(move |name| (module, [b"\0".as_slice(), name].concat()))
            })
            .collect()
    }
}
