//! What chains of weak externals and alternate names lead to. Each walk is
//! short in most links, but names of one long chain or cycle share the rest.
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId};
use bald_name_table::KeyedMap;
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_names::chains::Ends;
use bald_pe_names::set::NameSet;
use bald_pe_resolve_target::{DiscardedLocal, RelocTargetContext, resolve_target};
use bald_pe_write_prepare::Prepared;
use rustc_hash::FxHashMap;

/// The names that a link's imports, definitions and aliases leave undefined.
pub(crate) struct Undefined<'c, 'a> {
    context: RelocTargetContext<'c, 'a>,
    ends: Ends<bool>,
}

impl<'c, 'a> Undefined<'c, 'a> {
    /// `context` is the link's, without an object.
    pub(crate) fn new(context: RelocTargetContext<'c, 'a>) -> Self {
        Self { context, ends: Ends::default() }
    }

    /// Whether `resolve_name` fails for a name without an absolute fallback.
    pub(crate) fn contains(&self, name: &[u8]) -> bool {
        let context = &self.context;
        let step = |name: &'_ [u8]| {
            let slot = name.strip_prefix(b"__imp_").is_some_and(|base| context.import_slot_rvas.contains_key(base));
            if slot
                || name == b"__ImageBase"
                || context.definitions.contains_key(name)
                || context.absolutes.contains_key(name)
            {
                return Err(true);
            }
            if let Some(&next) = context.coff_weak.get(name) {
                return Ok(next);
            }
            if context.thunk_rvas.contains_key(name) {
                return Err(true);
            }
            context.alternate_names.get(name).copied().ok_or(false)
        };
        let aliases = || context.coff_weak.keys().chain(context.alternate_names.keys()).copied();
        !self.ends.follow(name, false, step, aliases)
    }

    /// Whether the target of a relocation to this symbol resolves, where
    /// `context` is the same link's with the object's own tables.
    pub(crate) fn resolves(
        &self,
        object: &CoffObject<'_>,
        symbol: SymbolId,
        context: &RelocTargetContext<'_, '_>,
    ) -> bool {
        let Some(named) = object.symbols.get(symbol.index()) else { return false };
        if context.coff_weak.len() + context.alternate_names.len() > FEW
            && named.section_number == 0
            && matches!(named.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL)
            && context.x64_import_slots.is_none()
            && !(object.weak_fallback_index(symbol).and_then(|default| object.symbols.get(default.index())))
                .is_some_and(|default| default.section_number == IMAGE_SYM_ABSOLUTE)
            && self.contains(object.symbol_name(&named))
        {
            return false;
        }
        resolve_target(object, &named, symbol, context, DiscardedLocal::Winner).is_ok()
    }
}

/// Chains of so few aliases are followed again for each relocation.
const FEW: usize = 16;

/// The names that only collected COMDATs define, for lld-link's report.
pub(crate) struct Collected<'c, 'a> {
    names: &'c NameSet<'a>,
    prepared: &'c Prepared<'a>,
    /// The targets of each name's anti-dependencies that nothing live defines.
    blocked: bald_par::Once<KeyedMap<&'a [u8], Vec<&'a [u8]>>>,
    ends: Ends<bool>,
}

impl<'c, 'a> Collected<'c, 'a> {
    pub(crate) fn new(names: &'c NameSet<'a>, prepared: &'c Prepared<'a>) -> Self {
        Self { names, prepared, blocked: bald_par::Once::new(), ends: Ends::default() }
    }

    /// Whether `name`, which nothing live defines, still resolves in lld-link's
    /// symbol table: to a collected COMDAT's definition directly, through a
    /// weak external's default or `/ALTERNATENAME` chain, or as `__imp_X` with
    /// X so defined (lld-link's local import). Checked only for a reference that
    /// failed, so ordinary links never reach it.
    pub(crate) fn reached_from(&self, name: &[u8]) -> bool {
        let symbols = &self.prepared.symbols;
        let blocked = self.blocked.get_or_init(|| {
            let mut blocked: KeyedMap<_, Vec<_>> = KeyedMap::default();
            for &(from, target) in &symbols.blocked_anti_aliases {
                blocked.entry(from).or_default().push(target);
            }
            blocked
        });
        let defined = |name: &[u8]| {
            self.names.contains(name) || name.strip_prefix(b"__imp_").is_some_and(|base| self.names.contains(base))
        };
        let step =
            |name: &'_ [u8]| {
                // An anti-dependency chain stops at a target nothing live defines;
                // a collected COMDAT's definition of it still resolves it.
                if defined(name)
                    || blocked.get(name).into_iter().flatten().any(|&target| {
                        defined(target) || crate::discarded_exit(self.prepared, name, target, self.names)
                    })
                {
                    return Err(true);
                }
                symbols.alias_target(name).ok_or(false)
            };
        let aliases = || symbols.coff_weak_by_source.keys().chain(symbols.alternate_by_source.keys()).copied();
        self.ends.follow(name, false, step, aliases)
    }
}

/// Let each alias of a long chain to an import lead to it at once, as every
/// relocation of each follows its aliases. `symbols` is otherwise complete.
/// Chains to definitions were settled with these. Others stay, since /FORCE
/// gives the names along them values.
pub(crate) fn shorten<'a>(symbols: &mut Symbols<'a>, prepared: &Prepared<'a>, imports: &ImportAddresses) {
    let (alternate, weak) = (&prepared.symbols.alternate_by_source, &prepared.symbols.coff_weak_by_source);
    for (at, aliases) in [alternate, weak].into_iter().enumerate() {
        if aliases.len() <= FEW {
            continue;
        }
        // The import that following only aliases of this kind comes to.
        let step = |name: &'a [u8]| {
            if name == b"__ImageBase" || symbols.definitions.contains_key(name) || symbols.absolutes.contains_key(name)
            {
                return Err(None);
            }
            if name.strip_prefix(b"__imp_").is_some_and(|base| imports.slots.contains_key(base)) {
                return Err(Some(name));
            }
            match weak.get(name) {
                Some(&next) if at == 1 => Ok(next),
                Some(_) => Err(None),
                None if imports.thunks.contains_key(name) => Err(Some(name)),
                None if at == 0 => alternate.get(name).copied().ok_or(None),
                None => Err(None),
            }
        };
        let mut ends = FxHashMap::default();
        let mut short = None;
        for (&from, &to) in aliases {
            // A weak name's own import slot as its default has a meaning in `resolve_name`.
            let own_slot = |name: &[u8]| name.strip_prefix(b"__imp_") == Some(from);
            if let Some(end) = bald_pe_names::chains::end(&mut ends, to, None, step)
                && end != to
                && !own_slot(to)
                && !own_slot(end)
            {
                short.get_or_insert_with(|| aliases.clone()).insert(from, end);
            }
        }
        symbols.short_aliases[at] = short;
    }
}
