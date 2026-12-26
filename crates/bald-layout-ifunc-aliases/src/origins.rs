//! What the names of IFUNCs stand for, with long chains of aliases followed once.
use crate::ResolverPlace;
use bald_got_key::GotTarget;
use bald_input_types::{FileRef, GlobalId, InputSymbolId};
use bald_iplt_table::{IpltSlotId, IpltTable};
use bald_resolve_types::Resolution;
use rustc_hash::FxHashMap;

/// With fewer script symbols than this, every chain is short enough to follow for each name.
const LONG: usize = 32;

/// The input symbols that names stand for.
pub struct Origins<'a, 'link> {
    resolution: &'a Resolution<'link>,
    /// The answer for each alias of the script, if there are many.
    known: FxHashMap<GlobalId, Option<InputSymbolId>>,
}

impl<'a, 'link> Origins<'a, 'link> {
    /// `ifuncs` is whether an input defines an IFUNC. If none does, few names are looked up.
    pub fn new(resolution: &'a Resolution<'link>, ifuncs: bool) -> Self {
        let mut known = FxHashMap::default();
        if ifuncs && resolution.script_symbols.len() >= LONG {
            let mut names = Vec::new();
            for symbol in &resolution.script_symbols {
                if symbol.alias.is_some() {
                    follow(resolution, &mut known, &mut names, symbol.global);
                }
            }
        }
        Self { resolution, known }
    }

    /// The input symbol that a name stands for, through aliases of the linker.
    pub(crate) fn origin(&self, id: GlobalId) -> Option<InputSymbolId> {
        if !self.known.is_empty()
            && let Some(&origin) = self.known.get(&id)
        {
            return origin;
        }
        crate::lld::origin(self.resolution, id)
    }

    /// The place of an IFUNC's resolver.
    pub(crate) fn place(&self, files: &[FileRef<'_>], target: GotTarget) -> Option<ResolverPlace> {
        let target = match target {
            GotTarget::Global(id) => {
                let origin = self.origin(id)?;
                GotTarget::Local(origin.file, origin.sym)
            }
            GotTarget::Local(..) => target,
        };
        crate::resolver_place(files, self.resolution, target)
    }

    /// The native spelling whose metadata a linker-defined alias inherits.
    pub fn native_owner(&self, files: &[FileRef<'_>], id: GlobalId) -> Option<GlobalId> {
        let origin = self.origin(id)?;
        let index = origin.sym.index().checked_sub(files[origin.file.index()].first_global)?;
        let owner = *self.resolution.file_globals[origin.file.index()].get(index)?;
        (owner != id).then_some(owner)
    }

    /// [`add_targets`](crate::add_targets), which follows a chain only for the first name of each place.
    pub fn add_targets(
        &self,
        iplt: &mut IpltTable,
        places: &mut FxHashMap<ResolverPlace, IpltSlotId>,
        files: &[FileRef<'_>],
        targets: &[GotTarget],
        lld: bool,
    ) -> bool {
        if lld || self.known.is_empty() {
            return crate::add_targets(iplt, places, (files, self.resolution), targets, lld);
        }
        if iplt.keys.is_empty() {
            iplt.slots.reserve(targets.len());
            iplt.keys.reserve(targets.len());
        }
        targets.iter().all(|&target| match self.place(files, target) {
            Some(place) => match places.get(&place) {
                Some(&slot) => {
                    iplt.slots.insert(target, slot);
                    true
                }
                None => crate::add_targets(iplt, places, (files, self.resolution), &[target], lld),
            },
            None => iplt.try_add(target),
        })
    }
}

/// Note the origin of a name and of all names on the way there. `names` is an empty buffer.
fn follow(
    resolution: &Resolution<'_>,
    known: &mut FxHashMap<GlobalId, Option<InputSymbolId>>,
    names: &mut Vec<GlobalId>,
    mut id: GlobalId,
) {
    let origin = loop {
        if let Some(&origin) = known.get(&id) {
            break origin;
        }
        match crate::lld::definition(resolution, id) {
            Ok(origin) => break Some(origin),
            Err(None) => break None,
            Err(Some(target)) => {
                // Aliases of each other have no origin.
                known.insert(id, None);
                names.push(id);
                id = target;
            }
        }
    };
    known.extend(names.drain(..).map(|name| (name, origin)));
}

#[cfg(test)]
mod tests {
    use super::{LONG, Origins};
    use bald_input_name::NameHashContext;
    use bald_input_types::{FileId, GlobalId, InputSymbolId, SymbolId};
    use bald_resolve_types::{Definition, Global, ScriptSection, ScriptSymbol};
    use bald_test_support_relink_rng::Rng;

    /// Global `i` is an alias of `aliases[i]`, or else has the definition `i`.
    fn with_origins(aliases: &[Option<usize>], check: impl FnOnce(&Origins<'_, '_>)) {
        let context = NameHashContext::default();
        let mut resolution = bald_test_support_resolution::empty_resolution(context.keys(), Vec::new());
        for (index, alias) in aliases.iter().enumerate() {
            let mut global = Global::undefined(b"g");
            if let Some(alias) = alias {
                resolution.script_symbols.push(ScriptSymbol {
                    thumb: false,
                    global: GlobalId::from_usize_unchecked(index),
                    sym_type: bald_elf_types::STT_GNU_IFUNC,
                    section: ScriptSection::Evaluated,
                    alias: Some(GlobalId::from_usize_unchecked(*alias)),
                });
            } else if index % 8 != 0 {
                global.def = Definition::Section(symbol(index));
            }
            resolution.globals.push(global);
        }
        check(&Origins::new(&resolution, true));
    }

    fn symbol(index: usize) -> InputSymbolId {
        InputSymbolId::new(FileId::from_u32(0), SymbolId::from_u32(index as u32))
    }

    #[test]
    fn known_origins_are_those_at_the_ends_of_the_chains() {
        for seed in 0..500 {
            let mut rng = Rng::new(seed);
            let count = 1 + rng.below(4 * LONG);
            // With many aliases some of them lead to each other.
            let share = *rng.pick(&[50, 90, 98]);
            let aliases: Vec<_> = (0..count).map(|_| rng.chance(share).then(|| rng.below(count))).collect();
            with_origins(&aliases, |origins| {
                for index in 0..count {
                    let id = GlobalId::from_usize_unchecked(index);
                    assert!(origins.origin(id) == crate::lld::origin(origins.resolution, id), "seed {seed}");
                }
            });
        }
    }

    #[test]
    fn a_long_chain_is_followed_once() {
        const COUNT: usize = 300_000;
        for backwards in [false, true] {
            let aliases: Vec<_> = (0..COUNT)
                .map(|index| match backwards {
                    false => (index != 1).then(|| index.saturating_sub(1)),
                    true => (index != COUNT - 1).then_some(index + 1),
                })
                .collect();
            let end = if backwards { COUNT - 1 } else { 1 };
            with_origins(&aliases, |origins| {
                assert!(
                    (1..COUNT).all(|index| origins.origin(GlobalId::from_usize_unchecked(index)) == Some(symbol(end)))
                );
            });
        }
    }
}
