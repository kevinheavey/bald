mod distinct;
pub mod duplicates;
use anyhow::{Context, Result};
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY,
    SymbolId,
};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy)]
pub struct Alias<'a> {
    pub name: &'a [u8],
    pub fallback: &'a [u8],
    pub object: usize,
    pub target: SymbolId,
    pub search: u32,
}

impl<'a> Alias<'a> {
    #[inline]
    pub fn at(object: &'a CoffObject<'a>, oi: usize, index: usize) -> Result<Option<Self>> {
        if object.symbols.at(index).storage_class != IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            return Ok(None);
        }
        let Some((target, search)) = object.weak_external(SymbolId::from_usize_unchecked(index)) else {
            return Ok(None);
        };
        let fallback = object.symbols.get(target.index()).with_context(|| {
            format!(
                "{}: weak symbol {} names missing fallback {}",
                object.name,
                String::from_utf8_lossy(object.symbol_name(&object.symbols.at(index))),
                target.get()
            )
        })?;
        Ok(Some(Self {
            name: object.symbol_name(&object.symbols.at(index)),
            fallback: object.symbol_name(&fallback),
            object: oi,
            target,
            search,
        }))
    }
}

/// Ordinary aliases need just the existing name map. Track object-qualified
/// local targets, and optional-zero choices, only when such aliases occur.
#[derive(Default)]
pub struct Selection<'a> {
    pub names: FxHashMap<&'a [u8], &'a [u8]>,
    pub local: Vec<Alias<'a>>,
    pub ordered: Vec<(&'a [u8], &'a [u8])>,
    zero: FxHashMap<&'a [u8], (Alias<'a>, usize, usize)>,
    anti: FxHashMap<&'a [u8], (Alias<'a>, usize, usize)>,
    nonzero: Option<FxHashSet<&'a [u8]>>,
    last: bool,
    msvc: bool,
    gnu_ld: bool,
    auto_imports_loaded: bool,
    /// Loaded code imports, and whether each comes from a direct DLL.
    imports: std::cell::OnceCell<FxHashMap<Vec<u8>, bool>>,
    /// Those of direct DLLs that something needs by its plain name.
    strong: std::cell::OnceCell<FxHashSet<&'a [u8]>>,
}
impl<'a> Selection<'a> {
    /// Strict lld-link weak aliases replace an earlier conflicting fallback,
    /// even when /FORCE:MULTIPLE turns their duplicate error into a warning.
    pub fn last_wins(mut self, last: bool) -> Self {
        self.last = last;
        self
    }
    /// LINK keeps the first library-search default. Only SEARCH_ALIAS can
    /// supersede an existing anti-dependency.
    pub fn for_link(gnu_ld: bool, prefer_nonzero: bool, msvc: bool) -> Self {
        Self { last: !gnu_ld && !prefer_nonzero && !msvc, gnu_ld, msvc, ..Self::default() }
    }
    /// GNU direct-DLL exports replace optional aliases after the input scan.
    pub fn gnu_ld(mut self, gnu: bool) -> Self {
        self.gnu_ld = gnu;
        self
    }
    /// Anti-dependencies can resolve directly, but cannot be traversed
    /// from another weak alias, or an `/ALTERNATENAME` (whose pair is
    /// dropped), unless a real definition supplants them.
    pub fn stop_anti_chains(&mut self, alternates: &mut Vec<(&[u8], &[u8])>, resolved: impl Fn(&[u8]) -> bool) {
        self.stop_anti_chains_and_report(alternates, resolved, |_, _| {});
    }

    /// An ARM64EC link's `/ALTERNATENAME`s replace anti-dependencies, as
    /// lld-link's `resolveAlternateNames` does there: an alias of a plain
    /// name to an undefined one (a call through a guest exit thunk), or of an
    /// ARM64EC name, becomes an ordinary alias of the alternate name when
    /// that is defined or an ordinary alias. Call it before
    /// [`Self::stop_anti_chains`]; other links have no anti-dependency to
    /// replace or no ARM64EC object, and return at once.
    pub fn ec_alternates(
        &mut self,
        objects: &[CoffObject<'_>],
        alternates: &[(&'a [u8], &'a [u8])],
        resolved: impl Fn(&[u8]) -> bool,
    ) {
        if self.anti.is_empty()
            || alternates.is_empty()
            || !objects.iter().any(|object| bald_coff_types::is_arm64ec(object.header.machine))
        {
            return;
        }
        let mut alternates = alternates.to_vec();
        // lld-link's map visits them by name.
        alternates.sort_unstable();
        for (from, to) in alternates {
            let Some(&target) = self.names.get(from).filter(|_| self.anti.contains_key(from)) else { continue };
            if resolved(target) && !bald_pe_arm64ec_names::is_mangled(from) {
                continue;
            }
            if !resolved(to) && (!self.names.contains_key(to) || self.anti.contains_key(to)) {
                continue;
            }
            self.names.insert(from, to);
            self.anti.remove(from);
        }
        for (name, target) in &mut self.ordered {
            *target = self.names[*name];
        }
    }

    pub fn stop_anti_chains_and_report(
        &mut self,
        alternates: &mut Vec<(&[u8], &[u8])>,
        resolved: impl Fn(&[u8]) -> bool,
        mut blocked: impl FnMut(&'a [u8], &'a [u8]),
    ) {
        if self.anti.is_empty() {
            return;
        }
        alternates.retain(|&(_, to)| !self.anti.contains_key(to) || resolved(to));
        let mut stopped = Vec::new();
        for (&name, &target) in &self.names {
            if self.anti.contains_key(target) && !resolved(target) {
                stopped.push((name, target));
            }
        }
        for (name, target) in stopped {
            blocked(name, target);
            self.names.insert(name, name);
        }
        for (name, target) in &mut self.ordered {
            *target = self.names[*name];
        }
    }
    /// Replay one object's aliases with the same import ownership as GC.
    pub fn add_object<const ORDERED: bool>(
        &mut self,
        objects: &'a [CoffObject<'a>],
        object: usize,
        prefer_nonzero: bool,
        imports: Option<&[bald_coff_archive::ShortImport]>,
    ) -> Result<()> {
        let input = objects.get(object).context("weak alias object index out of range")?;
        for (index, symbol) in input.symbols.iter().enumerate() {
            if symbol.storage_class != IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                continue;
            }
            if let Some(alias) = Alias::at(input, object, index)? {
                self.insert_imported::<ORDERED>(objects, alias, prefer_nonzero, imports);
            }
        }
        Ok(())
    }
    /// [`Self::add_object`] for every object in order. The weak externals are
    /// found in parallel and inserted in input order.
    pub fn add_objects<const ORDERED: bool>(
        &mut self,
        par: &bald_par::Par,
        objects: &'a [CoffObject<'a>],
        prefer_nonzero: bool,
        imports: &[bald_coff_archive::ShortImport],
    ) -> Result<()> {
        use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
        let found: Vec<Vec<Alias<'a>>> = (par.iter(objects).enumerate())
            .map(|(oi, object)| {
                (object.symbol_index().weaks.iter())
                    .filter_map(|&index| Alias::at(object, oi, index as usize).transpose())
                    .collect()
            })
            .collect::<Result<_>>()?;
        self.insert_groups::<ORDERED>(par, objects, found, prefer_nonzero, imports);
        Ok(())
    }
    /// [`Self::insert_imported`] for every object's aliases, in order.
    pub fn insert_groups<const ORDERED: bool>(
        &mut self,
        par: &bald_par::Par,
        objects: &'a [CoffObject<'a>],
        groups: Vec<Vec<Alias<'a>>>,
        prefer_nonzero: bool,
        imports: &[bald_coff_archive::ShortImport],
    ) {
        // GNU ld's choice also depends on which object declares an alias.
        if self.gnu_ld {
            self.insert_all::<ORDERED>(objects, groups, prefer_nonzero, imports);
            return;
        }
        use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
        let aliases = distinct::distinct(par, objects, groups);
        // Most names have one alias, of a public symbol, and no import: that
        // it is the choice needs no more than finding this out, which reads
        // memory all over, by every worker.
        let fresh = self.names.is_empty();
        let code = self.imports.get_or_init(|| code_imports(imports));
        let plain: Vec<bool> = (par.iter(&aliases).with_min_len(256))
            .map(|&(alias, several)| is_choice(objects, alias, fresh && !several, code))
            .collect();
        // Growing would hash each name again, anywhere in memory.
        self.names.reserve(aliases.len());
        if ORDERED {
            self.ordered.reserve(aliases.len());
        }
        for ((alias, _), plain) in aliases.into_iter().zip(plain) {
            if plain {
                self.names.insert(alias.name, alias.fallback);
                if ORDERED {
                    self.ordered.push((alias.name, alias.fallback));
                }
            } else {
                self.insert_imported::<ORDERED>(objects, alias, prefer_nonzero, Some(imports));
            }
        }
    }
    fn insert_all<const ORDERED: bool>(
        &mut self,
        objects: &'a [CoffObject<'a>],
        groups: Vec<Vec<Alias<'a>>>,
        prefer_nonzero: bool,
        imports: &[bald_coff_archive::ShortImport],
    ) {
        for alias in groups.into_iter().flatten() {
            self.insert_imported::<ORDERED>(objects, alias, prefer_nonzero, Some(imports));
        }
    }
    /// A loaded code import defines its thunk; a weak external is only an
    /// alias and cannot replace that definition, regardless of input order.
    /// GNU ld gives a direct DLL's function a thunk only for a strong
    /// reference to its plain name: `__imp_` ones leave the weak default.
    /// Build this small index only when an alias occurs.
    pub fn insert_imported<const ORDERED: bool>(
        &mut self,
        objects: &'a [CoffObject<'a>],
        alias: Alias<'a>,
        prefer_nonzero: bool,
        imports: Option<&[bald_coff_archive::ShortImport]>,
    ) {
        if self.msvc && is_own_slot(objects, alias) {
            return;
        }
        if self.gnu_ld && !self.auto_imports_loaded {
            self.load_auto_imports::<ORDERED>(objects, prefer_nonzero);
        }
        if imports.is_some_and(|imports| self.is_imported(objects, alias, imports)) {
            return;
        }
        self.insert::<ORDERED>(objects, alias, prefer_nonzero);
    }

    /// Generated GNU auto-import aliases replace a COFF weak default. Replay
    /// them first so GC and final address resolution make the same choice.
    fn load_auto_imports<const ORDERED: bool>(&mut self, objects: &'a [CoffObject<'a>], prefer_nonzero: bool) {
        self.auto_imports_loaded = true;
        for (oi, object) in objects
            .iter()
            .enumerate()
            .filter(|(_, object)| bald_coff_types::SyntheticObject::AutoImport.is(&object.name))
        {
            for index in 0..object.symbols.len() {
                if let Ok(Some(alias)) = Alias::at(object, oi, index) {
                    self.insert::<ORDERED>(objects, alias, prefer_nonzero);
                }
            }
        }
    }

    /// Whether one of `imports` defines the name of `alias`.
    fn is_imported(
        &self,
        objects: &'a [CoffObject<'a>],
        alias: Alias<'a>,
        imports: &[bald_coff_archive::ShortImport],
    ) -> bool {
        let code = self.imports.get_or_init(|| code_imports(imports));
        if let Some(&direct) = code.get(alias.name)
            && (!(self.gnu_ld && direct)
                || self.strong.get_or_init(|| strongly_referenced(objects, code)).contains(alias.name))
        {
            return true;
        }
        self.msvc
            && alias.search == IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY
            && alias.name.strip_prefix(b"__imp_").is_some_and(|base| code.contains_key(base))
    }
    #[inline]
    pub fn insert<const ORDERED: bool>(
        &mut self,
        objects: &'a [CoffObject<'a>],
        alias: Alias<'a>,
        prefer_nonzero: bool,
    ) {
        // GNU ld keeps the first default, but reads LTO's modules as one: one
        // ThinLTO module's optional reference does not hide another's default.
        let prefer_nonzero = prefer_nonzero || self.gnu_ld && objects[alias.object].lto_generated;
        let target = &objects[alias.object].symbols.at(alias.target.index());
        let zero = target.section_number == IMAGE_SYM_ABSOLUTE && target.value == 0;
        let place = if first_default(&mut self.names, alias) {
            let position = if ORDERED { self.ordered.len() } else { 0 };
            if ORDERED {
                self.ordered.push((alias.name, alias.fallback));
            }
            Some((position, usize::MAX))
        } else {
            self.replace::<ORDERED>(objects, alias, prefer_nonzero && !zero)
        };
        let Some((position, mut local_position)) = place else { return };
        if target.storage_class != IMAGE_SYM_CLASS_EXTERNAL
            && (target.section_number > 0 || target.section_number == IMAGE_SYM_ABSOLUTE)
            && local_position == usize::MAX
        {
            local_position = self.local.len();
            self.local.push(alias);
        }
        if self.last || prefer_nonzero && zero {
            self.zero.insert(alias.name, (alias, position, local_position));
        }
        if alias.search == IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY {
            self.anti.insert(alias.name, (alias, position, local_position));
        }
    }

    /// Give `alias` the place of the one that its name has, if it is
    /// preferred: where that is in `ordered` and `local`. `nonzero`: a
    /// default other than zero is preferred, and `alias` has one.
    fn replace<const ORDERED: bool>(
        &mut self,
        objects: &'a [CoffObject<'a>],
        alias: Alias<'a>,
        nonzero: bool,
    ) -> Option<(usize, usize)> {
        if !self.may_replace(alias) {
            return None;
        }
        let weakest = if self.anti.is_empty() { None } else { self.anti.remove(alias.name) };
        // GNU's generated data-import alias supplants an optional
        // weak default just as a real archive definition does.
        if self.gnu_ld && alias.fallback.strip_prefix(b"__imp_") == Some(alias.name) {
            self.supplant::<ORDERED>(alias);
            return None;
        }
        let (index, local) = match weakest {
            Some((_, index, local)) => {
                self.zero.remove(alias.name);
                (index, local)
            }
            None => self.replaced_zero(objects, alias, nonzero)?,
        };
        self.names.insert(alias.name, alias.fallback);
        if ORDERED {
            self.ordered[index].1 = alias.fallback;
        }
        if local != usize::MAX {
            self.local[local] = alias;
        }
        Some((index, local))
    }

    /// Whether `alias` is of a kind that can replace another.
    fn may_replace(&self, alias: Alias<'a>) -> bool {
        if alias.search != IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY {
            return !self.msvc || alias.search == bald_coff_types::IMAGE_WEAK_EXTERN_SEARCH_ALIAS;
        }
        // An object that only takes an ARM64EC function's address
        // aliases its name to the plain one, and an object that
        // calls it to its exit thunk. The plain name can be x64
        // code, which ARM64EC code cannot branch to.
        self.anti.get(alias.name).is_some_and(|(old, _, _)| {
            old.fallback != alias.fallback
                && bald_pe_arm64ec_names::demangled(alias.name).as_deref() == Some(old.fallback)
        })
    }

    /// The place of the default that `alias` replaces if any later one does
    /// (`last`), or if that is zero and `alias` is not.
    fn replaced_zero(
        &mut self,
        objects: &'a [CoffObject<'a>],
        alias: Alias<'a>,
        nonzero: bool,
    ) -> Option<(usize, usize)> {
        if !self.last && !nonzero {
            return None;
        }
        let (old, index, local) = self.zero.remove(alias.name)?;
        // Resolve public fallback strength once, lazily, rather than
        // scanning all input symbols for each optional hook.
        if !self.last
            && objects[old.object].symbols.at(old.target.index()).storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && self.nonzero.get_or_insert_with(|| nonzero_definitions(objects)).contains(old.fallback)
        {
            return None;
        }
        Some((index, local))
    }

    /// Put GNU's data-import `alias` in the place of its name's default.
    fn supplant<const ORDERED: bool>(&mut self, alias: Alias<'a>) {
        let changed = self.names.insert(alias.name, alias.fallback) != Some(alias.fallback);
        if ORDERED && changed {
            for (name, target) in &mut self.ordered {
                if *name == alias.name {
                    *target = alias.fallback;
                }
            }
        }
        self.zero.remove(alias.name);
        if let Some(index) = self.local.iter().position(|old| old.name == alias.name) {
            self.local.remove(index);
            for (_, _, local) in self.zero.values_mut().chain(self.anti.values_mut()) {
                if *local == index {
                    *local = usize::MAX;
                } else if *local != usize::MAX && *local > index {
                    *local -= 1;
                }
            }
        }
    }
}

/// Whether `alias` is its name's choice for sure. `single`: the name has no
/// other alias.
#[inline]
fn is_choice(objects: &[CoffObject<'_>], alias: Alias<'_>, single: bool, code: &FxHashMap<Vec<u8>, bool>) -> bool {
    let target = &objects[alias.object].symbols.at(alias.target.index());
    single
        && alias.search != IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY
        && target.storage_class == IMAGE_SYM_CLASS_EXTERNAL
        && !code.contains_key(alias.name)
}

/// An anti-dependency from an import slot to its function is not a
/// pointer alias. The caller dereferences the slot, so it needs the
/// IAT entry (or a local import), never the thunk's instruction bytes.
fn is_own_slot(objects: &[CoffObject<'_>], alias: Alias<'_>) -> bool {
    alias.search == IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY
        && alias.name.strip_prefix(b"__imp_") == Some(alias.fallback)
        && objects[alias.object].symbols.at(alias.target.index()).storage_class == IMAGE_SYM_CLASS_EXTERNAL
}

/// Give `alias`'s name its fallback unless it has one. Whether it had none:
/// one lookup tells, by the size.
#[inline]
fn first_default<'a>(names: &mut FxHashMap<&'a [u8], &'a [u8]>, alias: Alias<'a>) -> bool {
    let known = names.len();
    names.entry(alias.name).or_insert(alias.fallback);
    names.len() > known
}

fn code_imports(imports: &[bald_coff_archive::ShortImport]) -> FxHashMap<Vec<u8>, bool> {
    let code = imports.iter().filter(|import| import.import_type == bald_coff_archive::IMPORT_TYPE_CODE);
    code.map(|import| (import.name.to_vec(), import.direct_dll)).collect()
}

// Only public absolute-zero fallbacks whose aliases are replaced need this
// index. Regular/common definitions override absolutes; the first absolute
// wins when /FORCE:MULTIPLE permits conflicting values.
#[cold]
fn nonzero_definitions<'a>(objects: &'a [CoffObject<'a>]) -> FxHashSet<&'a [u8]> {
    let mut definitions = FxHashMap::default();
    for object in objects {
        for symbol in object.symbols.iter() {
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                continue;
            }
            let name = object.symbol_name(&symbol);
            if symbol.section_number > 0 || symbol.common_size().is_some() {
                definitions.insert(name, true);
            } else if symbol.section_number == IMAGE_SYM_ABSOLUTE {
                definitions.entry(name).or_insert(symbol.value != 0);
            }
        }
    }
    definitions.into_iter().filter_map(|(name, nonzero)| nonzero.then_some(name)).collect()
}

#[cfg(test)]
/// Only links with weak aliases need an import-name rank index.
fn import_precedence<'a>(imports: impl Iterator<Item = (&'a [u8], usize)> + Clone) -> impl Fn(&[u8], u32) -> bool {
    let ranks = std::cell::OnceCell::new();
    move |name, rank| {
        ranks
            .get_or_init(|| {
                let mut ranks = FxHashMap::default();
                for (name, rank) in imports.clone() {
                    ranks.entry(name).and_modify(|first: &mut usize| *first = (*first).min(rank)).or_insert(rank);
                }
                ranks
            })
            .get(name)
            .is_some_and(|&first| first < rank as usize)
    }
}

/// The `imports` of direct DLLs that an object or an `/INCLUDE` directive needs
/// by their plain names.
#[cold]
fn strongly_referenced<'a>(objects: &'a [CoffObject<'a>], imports: &FxHashMap<Vec<u8>, bool>) -> FxHashSet<&'a [u8]> {
    let mut names = FxHashSet::default();
    for object in objects {
        let undefined = (object.symbols.iter())
            .filter(|symbol| symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number == 0)
            .map(|symbol| object.symbol_name(&symbol));
        let included = object.directive_values(bald_coff_directive_option::DirectiveOption::Include);
        names.extend(undefined.chain(included).filter(|&name| imports.get(name) == Some(&true)));
    }
    names
}

#[cfg(test)]
mod tests {
    #[test]
    fn repeated_import_names_keep_the_earliest_owner() {
        for ranks in [[2, 5], [5, 2]] {
            let imported = super::import_precedence(ranks.into_iter().map(|rank| (b"hook".as_slice(), rank)));
            assert!(!imported(b"hook", 2));
            assert!(imported(b"hook", 3));
            assert!(!imported(b"other", 6));
        }
    }
}
