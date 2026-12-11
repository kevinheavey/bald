//! Keep the regular symbol state established before LLD replaces IR inputs.
use anyhow::Result;
use bald_dynamic::DsoRefKind;
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{LazySym, MemberUnit, ObjectFile, RawInput};
use bald_lto_abi::{LDPK_COMMON, LDPK_DEF, LDPK_UNDEF, LDPK_WEAKDEF, LDPK_WEAKUNDEF};
use bald_lto_resolution::{ClaimedFile, NativeSymbols, lookup_name};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::Ordering;

pub fn preserve<'link>(
    storage: &'link LinkStorage,
    raw: &mut [RawInput<'link>],
    positions: &[usize],
    ranks: Option<&[usize]>,
    claimed: &[ClaimedFile<'_>],
    (keep_commons, native): (bool, &NativeSymbols<'_>),
) -> Result<()> {
    let mut definitions = FxHashSet::default();
    let mut strong = FxHashSet::default();
    let mut weak = FxHashMap::default();
    for file in claimed {
        for symbol in &file.symbols {
            let name = lookup_name(&symbol.name, true);
            match symbol.kind {
                LDPK_DEF | LDPK_WEAKDEF => {
                    definitions.insert(name);
                }
                LDPK_COMMON if keep_commons => {
                    definitions.insert(name);
                }
                LDPK_UNDEF => {
                    strong.insert(name);
                }
                LDPK_WEAKUNDEF => {
                    weak.entry(name)
                        .and_modify(|at: &mut usize| *at = (*at).min(file.position.index))
                        .or_insert(file.position.index);
                }
                _ => {}
            }
        }
    }
    // Selected native members are eager now. Consult the existing resolution
    // table only for lazy names, avoiding a second scan of native symbols.
    // A shared library settles only the members it precedes: the generated
    // objects sit at the first bitcode file, so a libcall only codegen adds
    // still takes an archive member read before the library (LLD #57207
    // bound it to the library, whose definition had displaced the lazy one).
    let shared_before = shared_positions(raw, native, positions);
    let settled = |name: &[u8], index: usize| {
        let lookup = lookup_name(name, true);
        definitions.contains(lookup)
            || native.defines(lookup, keep_commons)
            || native.dynamic.contains(lookup)
                && shared_before.get(name).is_none_or(|&library| library < positions[index])
    };
    for (index, unit) in raw.iter_mut().enumerate() {
        let settled = |name: &[u8]| settled(name, index);
        match unit {
            RawInput::Member(member) => {
                // Definitions settled before codegen, whether native or IR,
                // must not extract another provider during the final replay.
                if !member.syms.iter().any(|symbol| {
                    matches!(symbol,
                    LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) if settled(name))
                }) {
                    continue;
                }
                let (symbols, metadata): (Vec<_>, Vec<_>) = member
                    .syms
                    .iter()
                    .copied()
                    .zip(member.meta.iter().copied())
                    .filter(|(symbol, _)| {
                        !matches!(symbol,
                        LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) if settled(name))
                    })
                    .unzip();
                // SAFETY: all symbol-name borrows refer to this link's storage.
                let symbols = unsafe { storage.retain_borrowed(symbols) }.as_slice();
                let metadata = storage.retain(metadata).as_slice();
                *unit = storage.with_arena(|arena| {
                    RawInput::Member(unsafe {
                        arena.boxed_borrowed(MemberUnit {
                            grouped: member.grouped.load(Ordering::Relaxed).into(),
                            syms: symbols.into(),
                            meta: metadata,
                            read_until: member.read_until.load(Ordering::Relaxed).into(),
                            ..**member
                        })
                    })
                });
            }
            RawInput::Object(object) if !strong.is_empty() => {
                let Some(bytes) = bald_lto_wrap::strengthen_references(object.data, |name| strong.contains(name))
                else {
                    continue;
                };
                let bytes = storage.retain(bytes).as_slice();
                let parsed = bald_par::temp_root(|par| parse_object(par, storage, object.name, bytes))?;
                bald_input_parse::object_only::preserve_native_payload(parsed, object);
                let origin = object.origin;
                *unit = storage.with_arena(|arena| {
                    RawInput::Object(unsafe { arena.boxed_borrowed(ObjectFile { origin, ..parsed.clone() }) })
                });
            }
            RawInput::Dso(dso) if !weak.is_empty() => {
                for reference in &mut dso.refs {
                    if reference.kind == DsoRefKind::Strong
                        && !strong.contains(reference.name)
                        && weak
                            .get(reference.name)
                            .is_some_and(|&at| at < ranks.map_or(positions[index], |ranks| ranks[positions[index]]))
                    {
                        reference.kind = DsoRefKind::Weak;
                    }
                }
            }
            RawInput::Object(_) | RawInput::Dso(_) | RawInput::Lto(_) => {}
        }
    }
    Ok(())
}

/// Each name a lazy member defines and a shared library among `raw` defines
/// too, with the first such library's command-line position. A dynamic name
/// with no library here keeps settling every member.
fn shared_positions<'link>(
    raw: &[RawInput<'link>],
    native: &NativeSymbols<'_>,
    positions: &[usize],
) -> FxHashMap<&'link [u8], usize> {
    let mut names: FxHashMap<&'link [u8], usize> = FxHashMap::default();
    for unit in raw {
        let RawInput::Member(member) = unit else { continue };
        for symbol in member.syms.iter() {
            if let LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) = symbol
                && native.dynamic.contains(lookup_name(name, true))
            {
                names.insert(name, usize::MAX);
            }
        }
    }
    if names.is_empty() {
        return names;
    }
    for (index, unit) in raw.iter().enumerate() {
        let RawInput::Dso(dso) = unit else { continue };
        for (name, first) in &mut names {
            if dso.definition(lookup_name(name, true)).is_some() {
                *first = (*first).min(positions[index]);
            }
        }
    }
    names.retain(|_, first| *first != usize::MAX);
    names
}
