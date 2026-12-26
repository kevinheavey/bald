#![forbid(clippy::pub_use)]
mod discarded;
pub mod import_rva;
use anyhow::{Context, Result, bail};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_ABSOLUTE, Symbol, SymbolId};
use bald_error::implementation::integer_context_message as int_context_message;
use bald_pe_local_rvas::Locals;
use bald_pe_placements::Placements;
use bald_pe_write_plan::{Def, NO_RVA, Placement, RelocTarget};
use bstr::BString;
use rustc_hash::{FxHashMap, FxHashSet};

/// Policy for a local symbol in a COMDAT copy that did not survive selection.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DiscardedLocal {
    Forbid,
    Winner,
    Ignore,
}

/// A losing local contribution has no address; collected inputs keep the GC policy.
pub fn ignored_local(symbol: &bald_coff_types::Symbol, placements: &Placements) -> bool {
    symbol.section_number > 0
        && !matches!(
            symbol.storage_class,
            bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL | bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
        )
        && placements.get(symbol.section_number as usize - 1).is_some_and(Placement::discarded)
}

/// The section symbol GNU `ld -r` leaves of a COMDAT copy it dropped: local,
/// with a section definition, but in no section.
pub fn dropped_by_partial_link(symbol: &Symbol) -> bool {
    symbol.section_number == 0
        && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_STATIC
        && symbol.aux_count != 0
}

/// The externals defined in sections a GNU linker script discards, whose
/// references GNU ld clears. A COMDAT copy that lost to another is not
/// among them: a name that only it defines is undefined.
pub fn script_discards<'a>(objects: &'a [CoffObject<'a>], placements: &[Placements]) -> FxHashSet<&'a [u8]> {
    let named = objects.iter().zip(placements).flat_map(|(object, placements)| {
        let dead = move |symbol: &Symbol| {
            // Every common a script keeps is defined.
            symbol.common_size().is_some()
                || symbol.section_number > 0
                    && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    && placements.get(symbol.section_number as usize - 1).is_some_and(Placement::discarded_by_script)
        };
        object.symbols.iter().filter(dead).map(|symbol| object.symbol_name(&symbol))
    });
    named.collect()
}

/// Symbols COFF deliberately does not enter into the linker symbol table.
/// A discarded COMDAT's external can still bind to its winner, and LLD and
/// GNU ld take an external of a REMOVE section as undefined; the other
/// symbols of INFO/REMOVE contributions, and IMAGE_SYM_DEBUG, have no name
/// to resolve by.
pub fn absent_symbol(object: &CoffObject<'_>, symbol: &Symbol, placements: &Placements) -> bool {
    use bald_coff_types::{IMAGE_SCN_LNK_INFO, IMAGE_SCN_LNK_REMOVE};
    if symbol.section_number <= 0 {
        return symbol.section_number == -2;
    }
    let section = symbol.section_number as usize - 1;
    if !placements.get(section).is_some_and(Placement::discarded) {
        return false;
    }
    let flags = object.sections[section].characteristics & (IMAGE_SCN_LNK_INFO | IMAGE_SCN_LNK_REMOVE);
    flags == IMAGE_SCN_LNK_INFO || flags != 0 && symbol.storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
}

pub struct RelocTargetContext<'a, 'data> {
    pub objects: &'a [CoffObject<'data>],
    pub absolutes: &'a FxHashMap<&'data [u8], u64>,
    pub unresolved: &'a FxHashSet<&'data [u8]>,
    pub definitions: &'a bald_pe_names::names::NameMap<'data, Def>,
    pub alternate_names: &'a FxHashMap<&'data [u8], &'data [u8]>,
    pub coff_weak: &'a FxHashMap<&'data [u8], &'data [u8]>,
    pub local_rvas: Locals<'a>,
    pub placements: &'a Placements,
    /// The object's COMDAT roles, which only `DiscardedLocal::Winner` reads.
    pub comdats: &'a [Option<bald_pe_comdat::Comdat>],
    pub import_slot_rvas: &'a FxHashMap<BString, u64>,
    pub thunk_rvas: &'a FxHashMap<BString, u64>,
    /// An ARM64EC image's slots for x64 code's `__imp_` names, where those
    /// differ (`bald_pe_arm64ec_imports`): `None` elsewhere.
    pub x64_import_slots: Option<&'a FxHashMap<BString, u64>>,
    /// Names that only a weak reference's null default gives a value, in a
    /// GNU-style link, where a strong reference to one is undefined. In
    /// lld-link the default serves both.
    pub null_weak: &'a FxHashSet<&'data [u8]>,
}

/// Resolve a relocation's target symbol to an image RVA and, when applicable,
/// the output section containing it.
pub fn resolve_target(
    o: &CoffObject,
    sym: &Symbol,
    idx: SymbolId,
    context: &RelocTargetContext<'_, '_>,
    discarded_local: DiscardedLocal,
) -> Result<RelocTarget> {
    // Most targets are in a section of the image.
    if let Some((rva, placement)) = context.local_rvas.in_image(idx.index(), sym, context.placements) {
        return Ok(RelocTarget::image(rva, Some(placement.out)));
    }
    if absent_symbol(o, sym, context.placements) {
        bail!(
            "{}: relocation against symbol `{}` in a discarded section",
            o.name,
            String::from_utf8_lossy(o.symbol_name(sym))
        );
    }
    // Bound the parallel local-symbol table independently.
    let rva = context.local_rvas.get(idx.index()).with_context(|| {
        format!("{}: relocation names symbol {} but the table has {}", o.name, idx.get(), context.local_rvas.len())
    })?;
    if rva != NO_RVA {
        let input = usize::try_from(sym.section_number - 1).map_err(|conversion_error| {
            int_context_message(conversion_error, format!("{}: local relocation target has no section", o.name))
        })?;
        let placement = context.placements.get(input).with_context(|| {
            format!(
                "{}: relocation target names section {} but the object has {}",
                o.name,
                sym.section_number,
                context.placements.len()
            )
        })?;
        return Ok(RelocTarget::image(rva, Some(placement.out)));
    }
    if sym.section_number == IMAGE_SYM_ABSOLUTE && sym.storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL {
        return Ok(RelocTarget::absolute_value(sym.value as u64));
    }
    if sym.section_number > 0
        && sym.storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
        && sym.storage_class != bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
    {
        if discarded_local == DiscardedLocal::Ignore && ignored_local(sym, context.placements) {
            return Ok(RelocTarget::absolute_value(0));
        }
        if discarded_local == DiscardedLocal::Winner
            && let Some(target) = discarded::resolve(o, sym, context)
        {
            return Ok(target);
        }
        bail!(
            "{}: relocation against local symbol `{}` in a discarded section",
            o.name,
            String::from_utf8_lossy(o.symbol_name(sym))
        );
    }
    // GNU COFF uses IMAGE_WEAK_EXTERN_SEARCH_NOLIBRARY with an
    // absolute-zero fallback for optional hooks such as
    // `__cxa_pure_virtual`. Absolute symbols are intentionally absent
    // from `defs` (they have no output section), so resolve that aux
    // target directly instead of reporting the weak name undefined.
    let absolute_fallback = || {
        let fallback = o.symbols.get(o.weak_fallback_index(idx)?.index())?;
        (fallback.section_number == IMAGE_SYM_ABSOLUTE).then_some(fallback.value as u64)
    };
    // A definition `resolve_name` would find first, found by the symbol's
    // name ID where the definitions index them.
    let id = context.definitions.id_table().and_then(|table| o.name_ids(table)?.get(idx.index()).copied());
    if let Some(id) = id.filter(|&id| id != u32::MAX)
        && let Some(d) = context.definitions.get_at(Some(id as usize), || o.symbol_name(sym))
    {
        return Ok(RelocTarget::image(d.rva, Some(d.out)));
    }
    if let Some(slots) = context.x64_import_slots
        && o.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64
        && let Some(&slot) = o.symbol_name(sym).strip_prefix(b"__imp_").and_then(|import| slots.get(import))
        && context.definitions.get(o.symbol_name(sym)).is_none()
    {
        return Ok(RelocTarget::image(slot, None));
    }
    let resolved = resolve_name(o.symbol_name(sym), context, absolute_fallback);
    // Only an absolute target can be a null default, and few targets are.
    if !context.null_weak.is_empty()
        && resolved.as_ref().is_ok_and(|target| target.absolute() && target.rva == 0)
        && sym.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
        && context.null_weak.contains(o.symbol_name(sym))
        && !context.unresolved.contains(o.symbol_name(sym))
    {
        return Err(bald_error::resolution(bald_pe_names::undefined_symbol(o.symbol_name(sym), "", PLAIN)));
    }
    if resolved.is_err()
        && discarded_local == DiscardedLocal::Ignore
        && o.weak_fallback_index(idx).and_then(|fallback| o.symbols.get(fallback.index())).is_some_and(|fallback| {
            fallback.section_number > 0
                && context.placements.get(fallback.section_number as usize - 1).is_some_and(|p| p.dropped())
        })
    {
        // A non-allocated debug reference to a collected weak definition has
        // the same null tombstone as a direct reference to its dead section.
        return Ok(RelocTarget::absolute_value(0));
    }
    resolved
}

/// How this crate's errors spell a name.
const PLAIN: bald_pe_names::Spelling = bald_pe_names::Spelling { i386: false, gnu: false, demangle: false };

/// Resolve a symbol by name, as an undefined reference to it resolves:
/// the image base, a definition, an absolute value, an import's slot or
/// thunk, or what a weak or alternate name leads to. `absolute_fallback` is
/// the absolute value a weak reference named `original` falls back to.
pub fn resolve_name(
    original: &[u8],
    context: &RelocTargetContext<'_, '_>,
    absolute_fallback: impl Fn() -> Option<u64>,
) -> Result<RelocTarget> {
    // Both spellings are conventional linker-defined symbols for the PE
    // image base. Their RVA is zero; absolute relocations add ImageBase in
    // `apply_reloc`, which produces the loader-visible virtual address.
    let mut name = original;
    for _ in 0..=context.alternate_names.len() + context.coff_weak.len() {
        if let Some(d) = context.definitions.get(name) {
            return Ok(RelocTarget::image(d.rva, Some(d.out)));
        }
        if let Some(&value) = context.absolutes.get(name) {
            return Ok(if matches!(value, 0 | u64::MAX) && context.unresolved.contains(name) {
                RelocTarget::placeholder(value)
            } else {
                RelocTarget::absolute_value(value)
            });
        }
        if name == b"__ImageBase" {
            return Ok(RelocTarget::image(0, None));
        }
        // `__imp_<X>` is the address of X's IAT slot, which defines the name
        // even if an object has a weak default for it.
        if let Some(x) = name.strip_prefix(b"__imp_")
            && let Some(&slot) = context.import_slot_rvas.get(x)
        {
            return Ok(RelocTarget::image(slot, None));
        }
        if let Some(&fallback_name) = context.coff_weak.get(name) {
            // GNU's auto-import of `x` replaces every optional default of `x`.
            if name == original
                && fallback_name.strip_prefix(b"__imp_") != Some(name)
                && let Some(value) = absolute_fallback()
            {
                return Ok(RelocTarget::absolute_value(value));
            }
            name = fallback_name;
            continue;
        }
        // A bare code import resolves to its jump thunk.
        if let Some(&t) = context.thunk_rvas.get(name) {
            return Ok(RelocTarget::image(t, None));
        }
        let Some(&next) = context.alternate_names.get(name) else {
            break;
        };
        name = next;
    }
    Err(bald_error::resolution(bald_pe_names::undefined_symbol(original, "", PLAIN)))
}
