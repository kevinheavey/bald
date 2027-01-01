//! Only order-independent, uniquely defined public namespaces may commute.
pub mod shared;
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_LNK_COMDAT, IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL,
};
use bald_failure::Failure;
use bald_pe_incr_state::state::name_key;
use bald_relink_reuse::Key;
#[inline]
pub fn semantic(name: &str) -> bool {
    !matches!(
        bald_coff_types::SyntheticObject::of(name),
        Some(
            bald_coff_types::SyntheticObject::AutoImport
                | bald_coff_types::SyntheticObject::Incremental
                | bald_coff_types::SyntheticObject::Removed
        )
    )
}

pub struct Namespace {
    pub strong: Vec<u128>,
    pub common: Vec<u128>,
    pub guard: [u8; 16],
}
fn eligible(object: &CoffObject<'_>) -> Result<(), Failure> {
    let command_line = bald_coff_types::SyntheticObject::CommandLine.is(&object.name);
    if !command_line
        && object.directives().any(|(name, value)| !name.eq_ignore_ascii_case(b"aligncomm") || value.is_none())
    {
        return Err(Failure::Unproven);
    }
    for (si, header) in object.sections.iter().enumerate() {
        if header.characteristics & IMAGE_SCN_LNK_COMDAT != 0 {
            return Err(Failure::Unproven);
        }
        let name = object.section_name_at(si);
        if name != b".drectve"
            && (name.contains(&b'$')
                || matches!(name, b".tls" | b".CRT" | b".pdata" | b".xdata" | b".llvm.call-graph-profile"))
        {
            return Err(Failure::Unproven);
        }
        if object.is_droppable_section(si) {
            continue;
        }
        // A private section-relative reference can denote the end of an empty
        // contribution, whose neighbour changes when archive members commute.
        for relocation in object.relocs(si).filter(|r| r.rtype != 0) {
            let target = object.symbols.get(relocation.symbol.index()).ok_or(Failure::Unproven)?;
            if target.storage_class != IMAGE_SYM_CLASS_EXTERNAL && target.section_number != IMAGE_SYM_ABSOLUTE {
                return Err(Failure::Unproven);
            }
        }
    }
    Ok(())
}
pub fn parse(object: &CoffObject<'_>) -> Option<Namespace> {
    eligible(object).ok()?;
    let mut strong = Vec::new();
    let mut common = Vec::new();
    for symbol in object.symbols.iter() {
        if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            return None;
        }
        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
            continue;
        }
        if symbol.section_number > 0 {
            let section = object.sections.get(symbol.section_number as usize - 1)?;
            if symbol.value >= section.size_of_raw_data.max(section.virtual_size) {
                return None;
            }
        }
        let key = name_key(object.symbol_name(&symbol));
        if symbol.common_size().is_some() {
            common.push(key);
        } else if symbol.section_number > 0 || symbol.section_number == IMAGE_SYM_ABSOLUTE {
            strong.push(key);
        }
    }
    strong.sort_unstable();
    if strong.windows(2).any(|pair| pair[0] == pair[1]) {
        return None;
    }
    common.sort_unstable();
    common.dedup();
    Some(finish(object, strong, common))
}
fn finish(object: &CoffObject<'_>, strong: Vec<u128>, common: Vec<u128>) -> Namespace {
    let mut guard = Key::with_capacity(64 + strong.len().min(1024) * 24);
    guard.bytes(b"pe-commutative-namespace");
    guard.word(u64::from(bald_coff_types::SyntheticObject::CommandLine.is(&object.name)));
    guard.word(strong.len() as u64);
    // The command-line directive carrier keeps a fixed position. Freeze its
    // complete bytes; a loose input imitating its name cannot change policy.
    if bald_coff_types::SyntheticObject::CommandLine.is(&object.name) {
        guard.compact_bytes(&bald_pe_write_plan::coff_content_digest(object));
    }
    for key in &strong {
        guard.compact_bytes(&key.to_le_bytes());
    }
    Namespace { strong, common, guard: guard.finish() }
}

/// Selection consumes external declarations in symbol order, but not their
/// numeric values or COMMON sizes. ALIGNCOMM changes coalesced storage only.
///
/// A plain reference to a name whose first definer in the link's archives is
/// an import member (`imported`) is left out: whenever and wherever the walk
/// meets it, it can load only that import member, which defines nothing
/// else and refers to nothing, so adding or removing one changes no object's
/// selection or order. A link that records other import offers than the
/// patch sees records other dependencies, which then do not match.
///
/// So is a definition of a name `private` to the object: it is the name's
/// only definer and user, so no fetch or binding anywhere depends on it, whether an
/// edit adds it, removes it or renames it (a string literal whose contents,
/// `__FILE__:__LINE__` in an assert say, changed).
pub fn dependencies(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    imported: &(dyn Fn(u128) -> bool + Sync),
    private: &(dyn Fn(&[u8]) -> bool + Sync),
) -> [u8; 16] {
    dependencies_without(par, object, imported, private, &|_| false)
}

/// [`dependencies`] without the symbols `skip` names: an edit's additions
/// that select nothing another way, so that the rest can be compared with
/// the dependencies recorded before them.
pub fn dependencies_without(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    imported: &(dyn Fn(u128) -> bool + Sync),
    private: &(dyn Fn(&[u8]) -> bool + Sync),
    skip: &(dyn Fn(&bald_coff_types::Symbol) -> bool + Sync),
) -> [u8; 16] {
    let considered = |symbol: bald_coff_types::Symbol| {
        if !matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) || skip(&symbol) {
            return false;
        }
        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
            return true;
        }
        let key = || name_key(object.symbol_name(&symbol));
        let reference = symbol.section_number == 0 && symbol.value == 0;
        !(reference && imported(key()) || symbol.section_number > 0 && private(object.symbol_name(&symbol)))
    };
    // The walk adds an object's definitions, then follows its references in
    // order (`bald_pe_extract_scan::queue`): each kind keeps its order, but
    // where references fall among definitions, which an edit's new code
    // can reorder, selects nothing.
    let plain_reference = |symbol: &bald_coff_types::Symbol| {
        symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number == 0 && symbol.value == 0
    };
    // Each definition's test may look its name up twice in the image's
    // tables, and a Debug object has tens of thousands: test them in parallel.
    use rayon::prelude::*;
    let counted: Vec<bool> = if object.symbols.len() < 1024 {
        object.symbols.iter().map(considered).collect()
    } else {
        object.symbols.par_iter(par).map(considered).collect()
    };
    let declared = object.symbols.iter().enumerate().filter(|&(index, _)| counted[index]);
    let ordered: Vec<(usize, bald_coff_types::Symbol)> = declared
        .clone()
        .filter(|(_, symbol)| !plain_reference(symbol))
        .chain(declared.filter(|(_, symbol)| plain_reference(symbol)))
        .collect();
    let mut key = Key::with_capacity(64 + object.symbols.len().min(1024) * 32);
    key.bytes(b"pe-selection-dependencies-5");
    key.word(object.header.machine as u64);
    key.word(ordered.len() as u64);
    key.word(ordered.iter().filter(|(_, symbol)| plain_reference(symbol)).count() as u64);
    for (index, symbol) in ordered {
        let fallback = object.weak_fallback_index(bald_coff_types::SymbolId::from_usize_unchecked(index));
        key.compact_bytes(object.symbol_name(&symbol));
        let flags = u64::from(symbol.storage_class)
            | u64::from(symbol.sym_type) << 8
            | u64::from(symbol.section_number > 0) << 24
            | u64::from(symbol.section_number == IMAGE_SYM_ABSOLUTE) << 25
            | u64::from(symbol.common_size().is_some()) << 26
            | u64::from(symbol.section_number == 0) << 27
            | u64::from(fallback.is_some()) << 28;
        key.word(flags);
        if let Some(fallback) = fallback {
            let target = object.symbols.get(fallback.index());
            key.word(u64::from(target.is_some()));
            if let Some(target) = target {
                key.compact_bytes(object.symbol_name(&target));
            }
            // The search mode, not the target's symbol index before it: that
            // moves with every symbol an edit adds earlier, and the target is
            // hashed by name above.
            let aux = object.first_aux_record(index);
            key.word(u64::from(aux.is_some()));
            if let Some(aux) = aux {
                key.compact_bytes(aux.get(4..8).unwrap_or(aux));
            }
        }
    }
    // `/FAILIFMISMATCH` selects nothing: its values count (patches admit
    // only the full link's), but not where they fall among the directives
    // that do, which a moved `#include` reorders.
    let checks = |directive: &[u8]| directive.eq_ignore_ascii_case(b"failifmismatch");
    let selecting = |directive: &[u8]| !directive.eq_ignore_ascii_case(b"aligncomm") && !checks(directive);
    key.word(object.directives().filter(|(directive, _)| selecting(directive)).count() as u64);
    for (directive, argument) in object.directives() {
        if !selecting(directive) {
            continue;
        }
        key.compact_bytes(directive);
        key.word(u64::from(argument.is_some()));
        if let Some(argument) = argument {
            key.compact_bytes(argument);
        }
    }
    let mut mismatches: Vec<Option<&[u8]>> =
        object.directives().filter(|(directive, _)| checks(directive)).map(|(_, argument)| argument).collect();
    mismatches.sort_unstable();
    key.word(mismatches.len() as u64);
    for argument in mismatches {
        key.word(u64::from(argument.is_some()));
        if let Some(argument) = argument {
            key.compact_bytes(argument);
        }
    }
    key.finish()
}

/// Whether a directive is `/DEFAULTLIB:` of one of `archives`.
pub fn linked_library(name: &[u8], value: Option<&[u8]>, archives: &[(String, [u8; 16])]) -> bool {
    let Some(value) = value.filter(|_| name.eq_ignore_ascii_case(b"defaultlib")) else { return false };
    let value = String::from_utf8_lossy(value).trim_matches('"').to_ascii_lowercase();
    let wanted = if std::path::Path::new(&value).extension().is_some() { value } else { value + ".lib" };
    archives.iter().any(|(path, _)| {
        std::path::Path::new(path).file_name().is_some_and(|file| file.to_string_lossy().eq_ignore_ascii_case(&wanted))
    })
}

/// Native placement already proves bindings, COMDAT transfer, unwind records
/// and PDB modules. In a link without a hashed image GUID, changes to that
/// graph need no frontend replay when input order has no other observable
/// effects. Ordered data, TLS, directives and call-graph layout stay outside
/// this proof; their selection must still be recomputed.
pub fn native_order_independent(object: &CoffObject<'_>) -> bool {
    order_independent_with(object, &[])
}

/// [`native_order_independent`] of an archive member a patch pulls in,
/// admitting too a `/DEFAULTLIB` of one of `archives`, which the link
/// already searches (every MSVC and clang-cl object asks for its CRT so),
/// and `/FAILIFMISMATCH`, which only checks (placement admits only pairs
/// the image agrees on).
pub fn order_independent_with(object: &CoffObject<'_>, archives: &[(String, [u8; 16])]) -> bool {
    if !bald_coff_types::SyntheticObject::CommandLine.is(&object.name)
        && object.directives().any(|(name, value)| {
            !(name.eq_ignore_ascii_case(b"aligncomm") && value.is_some())
                // A link that exports automatically refuses the new object
                // (`bald_pe_incr_export_patch::note`).
                && !name.eq_ignore_ascii_case(b"exclude-symbols")
                && !(!archives.is_empty() && name.eq_ignore_ascii_case(b"failifmismatch"))
                && !linked_library(name, value, archives)
        })
    {
        return false;
    }
    object.sections.iter().enumerate().all(|(index, _)| {
        let name = object.section_name_at(index);
        let base = bald_coff_types::subsection::Namespace::of(name).bytes();
        ![b".CRT".as_slice(), b".tls", b".ctors", b".dtors", b".eh_frame", b".llvm.call-graph-profile"]
            .iter()
            .any(|section| base.eq_ignore_ascii_case(section))
            && (!name.contains(&b'$') || matches!(base, b".text" | b".pdata" | b".xdata" | b".debug"))
    })
}

#[cfg(test)]
mod tests;
