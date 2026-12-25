//! A name a re-placed object's weak alias may now bind otherwise than the full
//! link did, which refuses the patch (`bald_pe_incr_place::place`), and which
//! functions a patch may not move behind a jump.
use bald_coff::CoffObject;
use bald_pe_incr_state::state::State;

/// Whether the function `key` may not move and leave a jump at its old address
/// `rva`: the image's entry code, and what other objects' debug records
/// describe, which must name the code itself.
pub fn keeps_no_jump(state: &State, key: u128, rva: u64) -> bool {
    state.code.entry.binary_search(&rva).is_ok() || state.roots.as_ref().is_some_and(|roots| roots.described(key))
}

enum AliasDisposition<'a> {
    Kept,
    SameTarget,
    UnchangedReplay,
    CompetingMember(&'a [u8]),
}

/// A weak alias of the object's for a name another object's archive member
/// defines. A full link pulls no member for a name a loose object already
/// aliases, so the alias may now win over the member the image holds. An
/// alias the full link saw lose to the member stands, as does one the name
/// resolved through (MSVC's `??_E` aliasing a `??_G` whose COMDAT copy was
/// another member's: taken for a member's definition, it refused every
/// re-placing patch of CMake's MSVC Debug build), and every alias of an
/// object unchanged since the full link (a recorded user a patch replays).
pub fn alias_over_member<'o>(state: &State, oi: usize, object: &'o CoffObject<'_>) -> Option<&'o [u8]> {
    let key = bald_pe_incr_state::state::name_key;
    let unchanged = std::cell::OnceCell::new();
    let unchanged = || {
        *unchanged.get_or_init(|| bald_pe_write_plan::coff_bytes_digest(object.data) == Some(state.objects[oi].digest))
    };
    let classify = |index| {
        let target = object.weak_fallback_index(bald_coff_types::SymbolId::from_usize_unchecked(index))?;
        let name = object.symbol_name(&object.symbols.at(index));
        let Some(bald_pe_incr_model::Resolved::Defined { rva, .. }) = state.resolve(name) else {
            return None;
        };
        if (state.kept_aliases).binary_search(&(oi as u32, key(name))).is_ok() {
            return Some(AliasDisposition::Kept);
        }
        let target = object.symbols.get(target.index()).map(|symbol| object.symbol_name(&symbol));
        if target.and_then(|target| state.resolve(target)).is_some_and(
            |resolved| matches!(resolved, bald_pe_incr_model::Resolved::Defined { rva: at, .. } if at == rva),
        ) {
            return Some(AliasDisposition::SameTarget);
        }
        if unchanged() {
            return Some(AliasDisposition::UnchangedReplay);
        }
        let definer = state.owner_of(rva)?;
        (definer != oi && state.objects[definer].is_member()).then_some(AliasDisposition::CompetingMember(name))
    };
    (0..object.symbols.len()).find_map(|index| match classify(index)? {
        AliasDisposition::CompetingMember(name) => Some(name),
        AliasDisposition::Kept | AliasDisposition::SameTarget | AliasDisposition::UnchangedReplay => None,
    })
}
