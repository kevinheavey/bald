//! What a COFF object contributes to lld-link and GNU lazy archive
//! extraction, without the shared name table: the plan both a full load
//! and a replay of recorded selection facts build summaries from.
use bald_coff as coff;
use bald_coff_types::{
    IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_UNDEFINED, SymbolId,
};
use std::borrow::Cow;

/// The local symbol an `/EXPORT:` specification roots, or `None` for a
/// forwarder.
pub fn coff_local_export_target(value: &[u8]) -> Option<&[u8]> {
    match memchr::memchr2(b',', b'=', value) {
        Some(equal) if value[equal] == b'=' => {
            let rest = &value[equal + 1..];
            // A dot before the first comma makes a forwarder. Search both
            // at once instead of scanning the target again for its dot.
            match memchr::memchr2(b',', b'.', rest) {
                Some(at) if rest[at] == b'.' => None,
                Some(end) => (end != 0).then_some(&rest[..end]),
                None => (!rest.is_empty()).then_some(rest),
            }
        }
        Some(end) => (end != 0).then_some(&value[..end]),
        None => (!value.is_empty()).then_some(value),
    }
}

/// The names a COFF object contributes to lazy archive extraction, in
/// interning order, collected without the shared name table.
pub struct SymbolPlan<'a> {
    pub names: Vec<Cow<'a, [u8]>>,
    pub defined: Vec<bool>,
    /// Which external symbol each name is, by index: `u32::MAX` for a weak
    /// alias's target or a directive's name. Empty for a plan made without
    /// the object.
    pub symbols: Vec<u32>,
    pub weak_indices: Vec<usize>,
    pub alternate_names: bool,
    pub exports: bool,
}

impl<'a> SymbolPlan<'a> {
    /// Translate a COFF object's symbol table into the format-neutral state
    /// used by lazy archive extraction. A common symbol is a definition for
    /// this purpose: it satisfies an unresolved reference unless a real
    /// definition is already present, and must not spuriously pull an archive
    /// member.
    pub fn new(o: &coff::CoffObject<'a>, gnu: bool) -> Self {
        let mut plan = Self {
            names: Vec::new(),
            defined: Vec::new(),
            symbols: Vec::new(),
            weak_indices: Vec::new(),
            alternate_names: o
                .directive_values(bald_coff_directive_option::DirectiveOption::AlternateName)
                .next()
                .is_some(),
            exports: !gnu && o.export_directives_in::<false>().next().is_some(),
        };
        // A COFF symbol count is a u32, leaving MAX outside every valid index.
        assert!(u32::try_from(o.symbols.len()).is_ok());
        let ec = bald_coff_types::is_arm64ec(o.header.machine);
        let mut push = |name: Cow<'a, [u8]>, defined: bool, symbol: Option<SymbolId>| {
            plan.names.push(name);
            plan.defined.push(defined);
            plan.symbols.push(symbol.map_or(u32::MAX, SymbolId::get));
        };
        for (index, s) in o.symbols.iter().enumerate() {
            let id = SymbolId::from_usize_unchecked(index);
            if s.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                // A weak external is an alias record, not an ordinary
                // definition. Once its member is selected, its auxiliary
                // target becomes a reachability root (LLVM-MinGW UCRT import
                // libraries rely on this to pull the underlying short-import
                // member).
                if let Some(fallback) = o.weak_fallback_index(id) {
                    if ec && ec_reference(o, id, fallback) {
                        push(Cow::Borrowed(o.symbol_name_at(id)), false, None);
                    } else {
                        // Retain indices, not new name IDs: default-library
                        // restarts must preserve the original interning and
                        // alias-root order.
                        plan.weak_indices.push(index);
                    }
                    // A static default is its object's own, whatever else a
                    // library calls by that name.
                    if o.symbols.get(fallback.index()).is_some_and(|s| s.storage_class != IMAGE_SYM_CLASS_STATIC) {
                        push(Cow::Borrowed(o.symbol_name_at(fallback)), false, None);
                    }
                }
                continue;
            }
            if s.section_number > 0 || s.section_number == IMAGE_SYM_ABSOLUTE || s.common_size().is_some() {
                push(Cow::Borrowed(o.symbol_name_at(id)), true, Some(id));
            } else if s.section_number == IMAGE_SYM_UNDEFINED {
                push(Cow::Borrowed(o.symbol_name_at(id)), false, Some(id));
            }
        }
        // `/INCLUDE:name` in `.drectve` is an artificial undefined reference;
        // directives in newly extracted members join the same fixpoint.
        for name in
            o.directive_values(bald_coff_directive_option::DirectiveOption::Include).filter(|name| !name.is_empty())
        {
            push(Cow::Owned(name.to_vec()), false, None);
        }
        if !gnu {
            for name in
                o.directive_values(bald_coff_directive_option::DirectiveOption::Entry).filter(|name| !name.is_empty())
            {
                let name = if o.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 && !name.starts_with(b"?") {
                    [b"_".as_slice(), name].concat()
                } else {
                    name.to_vec()
                };
                push(Cow::Owned(name), false, None);
            }
        }
        // A local `/EXPORT:public=target` is a reachability root: link.exe/LLD
        // extract `target`'s archive member though no relocation names it.
        // Forwarded exports do not. GNU processes .drectve exports after
        // archive extraction.
        if gnu {
            for name in o.export_directives_in::<true>().filter_map(coff_local_export_target) {
                push(Cow::Owned(name.to_vec()), false, None);
            }
        }
        plan
    }
}

/// Whether an ARM64EC object's weak external `id` is an anti-dependency
/// that fetches a library member as an undefined name does, as lld-link's
/// `isECAlias`: all but the alias of a function's plain name to its ARM64EC
/// name the object defines, which is part of the function.
fn ec_reference(o: &coff::CoffObject<'_>, id: SymbolId, fallback: SymbolId) -> bool {
    if o.weak_search(id) != Some(bald_coff_types::IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY) {
        return false;
    }
    let Some(target) = o.symbols.get(fallback.index()) else { return false };
    let defined = target.storage_class != bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
        && target.section_number != IMAGE_SYM_UNDEFINED;
    !defined || bald_pe_arm64ec_names::mangled(o.symbol_name_at(id)).as_deref() != Some(o.symbol_name_at(fallback))
}

/// Selection facts an earlier link recorded for archive members (see
/// `bald-pe-selection-facts`): what lld-link mode's selection reads from a
/// member, without parsing it.
pub trait RecordedMembers<'a>: Send + Sync {
    /// The lld-link mode plan of the member at `key` (a slot of `paths` and
    /// an offset in that archive), whose bytes are `member`; `None` unless a
    /// record holds it for the archive as it is now.
    fn plan(&self, paths: &[std::path::PathBuf], key: (usize, u64), member: &'a [u8]) -> Option<RecordedPlan<'a>>;
    /// Where the member at `key`'s directives are: `Some(None)` without a
    /// `.drectve` section, `Some(Some((section index, offset, size)))` with
    /// one, and `None` when the record does not say (several sections, or no
    /// record), so the member's section headers must be read.
    fn directives(&self, paths: &[std::path::PathBuf], key: (usize, u64)) -> Option<Option<(u32, u32, u32)>> {
        let _ = (paths, key);
        None
    }
}

/// A member's recorded plan.
pub struct RecordedPlan<'a> {
    pub plan: SymbolPlan<'a>,
    /// The names its weak externals alias, in symbol order.
    pub weak: Vec<&'a [u8]>,
    /// For each of the plan's names, then each weak alias: an archive of
    /// this link, as it was recorded, and the position in its symbol index
    /// of an entry with the same name, where the record has one.
    pub hints: Vec<Option<(usize, u32)>>,
}
