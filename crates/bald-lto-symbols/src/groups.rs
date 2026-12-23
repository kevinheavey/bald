//! Reconcile group ownership once all plugin claims are available.
use anyhow::Result;
use bald_input_parse::parse_object;
use bald_input_scan::scan_lazy_symbols;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, GsymMeta, LazySym, RawInput};
use bald_lto_abi::{LDPK_COMMON, LDPK_DEF, LDPK_WEAKDEF};
use bald_lto_comdat::{IrInput, NativeInput, Place, Selection};
use bald_lto_resolution::{ClaimedFile, NativeSymbols};
use rustc_hash::{FxHashMap, FxHashSet};
use std::ops::Range;

enum Candidate<'link> {
    Object(FileRef<'link>, Place),
    Member(bald_input_types::LazyRows<'link>, &'link str, Place),
    /// A member the archive selection left out: only its libcall exposure counts.
    Unselected(bald_input_types::LazyRows<'link>),
    Summary(Vec<LazySym<'link>>, &'link str, Place, bool),
}
impl<'link> Candidate<'link> {
    fn record<'names>(
        self,
        native: &mut NativeSymbols<'names>,
        groups: Option<&Selection>,
        preserve: &mut impl FnMut(&[u8]) -> bool,
    ) -> Result<()>
    where
        'link: 'names,
    {
        match self {
            Self::Object(object, position) => {
                if let Some(groups) = groups {
                    let mask = groups.native_mask(NativeInput { object, position })?;
                    native.record_object_selected(object, position, mask.as_deref(), preserve)?;
                } else {
                    native.record_object(object, position, preserve)?;
                }
            }
            Self::Member(symbols, name, position) => {
                for &symbol in symbols {
                    native.record(symbol, name, position, false);
                }
            }
            Self::Unselected(symbols) => {
                // Codegen may call a libcall this member defines and so
                // extract it after LTO. Its weak definitions that IR also
                // has (COMDAT copies of inline functions and their statics)
                // will then bind to the IR's, which must stay global: an
                // internalized copy leaves the member's references undefined.
                // So must an IR definition only the member refers to.
                for symbol in symbols {
                    if let LazySym::Def(name) | LazySym::StrongUndef(name) | LazySym::WeakUndef(name) = symbol
                        && preserve(name)
                    {
                        native.references.insert(name);
                    }
                }
            }
            Self::Summary(symbols, name, position, loaded) => {
                for symbol in symbols {
                    native.record(symbol, name, position, loaded);
                }
            }
        }
        Ok(())
    }
}
type Order<'a> = (&'a [usize], Option<&'a [bool]>, Option<&'a [u32]>, Option<&'a [usize]>);
fn visit<'link, const GROUPS: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    raw: &[RawInput<'link>],
    order: Order<'_>,
    call_members: &[bool],
    mut emit: impl FnMut(Candidate<'link>) -> Result<()>,
) -> Result<()> {
    let (positions, live, extracted, ranks) = order;
    for (index, unit) in raw.iter().enumerate() {
        let original = positions[index];
        let loaded = live.map(|rows| rows[original]);
        let position = crate::order::position(original, extracted.map_or(0, |rows| rows[original]), ranks);
        match unit {
            RawInput::Object(object) => emit(Candidate::Object(object, position))?,
            RawInput::Member(member) if loaded == Some(true) => {
                emit(Candidate::Object(parse_object(par, storage, member.name, member.data)?, position))?
            }
            RawInput::Member(member) if loaded.is_none() => {
                emit(Candidate::Member(member.symbols.lazy(), member.name, position))?
            }
            RawInput::Member(member) if call_members.get(original) == Some(&true) => {
                emit(Candidate::Unselected(member.symbols.lazy()))?
            }
            RawInput::Lto(unit) => {
                let loaded = !unit.lazy || loaded == Some(true);
                if GROUPS
                    && loaded
                    && unit.data.starts_with(b"\x7fELF")
                    && let Ok(object) = parse_object(par, storage, unit.name, unit.data)
                {
                    emit(Candidate::Object(object, position))?;
                } else if let Ok(symbols) = scan_lazy_symbols(par, storage, unit.name, unit.data) {
                    emit(Candidate::Summary(symbols, unit.name, position, loaded))?;
                }
            }
            RawInput::Member(_) | RawInput::Dso(_) => {}
        }
    }
    Ok(())
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn select<'link: 'names, 'names, 'keys>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    raw: &[RawInput<'link>],
    order: Order<'_>,
    group_ranks: Option<&[usize]>,
    claimed: &[ClaimedFile<'_>],
    keys: impl Fn(&ClaimedFile<'_>) -> &'keys [(usize, Vec<u8>)],
    (native, call_members): (&mut NativeSymbols<'names>, &[bool]),
) -> Result<Option<Selection>> {
    // Only losing copies of actual IR definitions need to stay external.
    // Tiny IR inputs require no table; build larger membership sets lazily,
    // only if a native group really loses.
    let mut ir_names: Option<FxHashSet<&[u8]>> = None;
    let defined = |kind| matches!(kind, LDPK_DEF | LDPK_WEAKDEF | LDPK_COMMON);
    let tiny = claimed.len() == 1 && claimed[0].symbols.len() <= 8;
    let mut preserve = |name: &[u8]| {
        if tiny {
            return claimed[0].symbols.iter().any(|symbol| defined(symbol.kind) && symbol.name == name);
        }
        ir_names
            .get_or_insert_with(|| {
                claimed
                    .iter()
                    .flat_map(|file| &file.symbols)
                    .filter(|symbol| defined(symbol.kind))
                    .map(|symbol| symbol.name.as_slice())
                    .collect()
            })
            .contains(name)
    };
    if !claimed.iter().flat_map(|file| &file.symbols).any(|symbol| symbol.has_comdat) {
        visit::<false>(par, storage, raw, order, call_members, |candidate| {
            candidate.record(native, None, &mut preserve)
        })?;
        return Ok(None);
    }
    let mut candidates = Vec::new();
    {
        visit::<true>(par, storage, raw, order, call_members, |candidate| {
            candidates.push(candidate);
            Ok(())
        })
    }?;
    let objects: Vec<_> = candidates
        .iter()
        .filter_map(|candidate| match candidate {
            Candidate::Object(object, position) => Some(NativeInput { object, position: *position }),
            Candidate::Member(..) | Candidate::Unselected(..) | Candidate::Summary(..) => None,
        })
        .collect();
    // A single IR file cannot lose to another IR group. For ordinary weak
    // groups keyed by their sole global, symbol resolution already selects
    // the same owner. Neither case needs a second table without native groups.
    let simple = (native.lld
        || !raw.iter().any(|unit| {
            matches!(unit, RawInput::Member(member)
        if !member.symbols.metadata().first().is_some_and(|meta| meta.flags & GsymMeta::PLAIN_NATIVE_MEMBER != 0))
        }))
        && !objects.iter().any(|file| file.object.comdat_groups.iter().any(|group| group.comdat))
        && (claimed.len() == 1
            || claimed.iter().all(|file| {
                keys(file).is_empty()
                    && file.symbols.iter().filter(|symbol| symbol.has_comdat).all(|symbol| symbol.kind == LDPK_WEAKDEF)
            }));
    let selected = if simple {
        None
    } else {
        let ir: Vec<_> = claimed
            .iter()
            .map(|file| IrInput { position: file.position, symbols: &file.symbols, keys: keys(file) })
            .collect();
        Some(Selection::new_ordered(storage.name_hash().keys(), &objects, &ir, native.lld, group_ranks)?)
    };
    for candidate in candidates {
        candidate.record(native, selected.as_ref(), &mut preserve)?;
    }
    Ok(selected)
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn preserve<'link, 'keys>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    raw: &mut Vec<RawInput<'link>>,
    generated: Range<usize>,
    selection: Option<&Selection>,
    claimed: &[ClaimedFile<'_>],
    keys: impl Fn(&ClaimedFile<'_>) -> &'keys [(usize, Vec<u8>)],
    // LLD's prevailing IR names; GNU instead suppresses late native groups,
    // and has the IR names that other native definitions replace.
    prevailing: Option<&mut FxHashMap<Vec<u8>, u8>>,
    preempted: Option<&FxHashSet<&[u8]>>,
) -> Result<usize> {
    let Some(selection) = selection else {
        return Ok(0);
    };
    let suppress_late = prevailing.is_none();
    let objects: Vec<_> = raw[generated.clone()]
        .iter()
        .filter_map(|unit| match unit {
            RawInput::Object(object) => Some(*object),
            RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
        })
        .collect();
    let ir: Vec<_> = claimed
        .iter()
        .map(|file| IrInput { position: file.position, symbols: &file.symbols, keys: keys(file) })
        .collect();
    let mut missing = selection.missing(&objects, &ir);
    let hashes = storage.name_hash().keys();
    let natives = raw.iter().enumerate().filter_map(|(index, unit)| match unit {
        RawInput::Object(object) => (!generated.contains(&index)).then_some(*object),
        RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
    });
    let replaced = |name: &[u8]| {
        prevailing.as_ref().is_some_and(|names| !names.contains_key(name))
            || preempted.is_some_and(|names| names.contains(name))
    };
    let vacated = selection.vacated(hashes, &missing, &objects, natives, &ir, replaced);
    missing.retain(|key| !vacated.contains(hashes, key));
    if let Some(prevailing) = prevailing {
        prevailing.retain(|name, _| !vacated.names.contains(name.as_slice()));
    }
    for (index, unit) in raw.iter_mut().enumerate() {
        if generated.contains(&index) {
            continue;
        }
        if suppress_late && let RawInput::Member(member) = unit {
            if member.symbols.metadata().first().is_some_and(|meta| meta.flags & GsymMeta::PLAIN_NATIVE_MEMBER != 0) {
                continue;
            }
            // A later plugin rescan must respect groups already claimed by
            // IR, even when codegen emits their definitions outside a group.
            if let Some(bytes) = bald_lto_wrap::suppress_groups(member.data, |name: &[u8]| {
                selection.ir_signature(storage.name_hash().keys(), name)
            }) {
                // Group suppression preserves the original dependent-library flag.
                *unit = crate::rewritten_member(par, storage, member, bytes, Some(member.has_deplibs))?;
            }
            continue;
        }
        let RawInput::Object(object) = unit else {
            continue;
        };
        let Some(mask) = selection.native_ir_mask(object, &vacated) else {
            continue;
        };
        let Some(bytes) = bald_lto_wrap::discard_groups(object.data, &mask) else {
            continue;
        };
        *unit = crate::rewritten_object(par, storage, object, bytes)?;
    }
    if missing.is_empty() {
        return Ok(0);
    }
    let holder = bald_lto_comdat::object::holder(par, storage, &missing)?;
    raw.insert(generated.start, RawInput::Object(holder));
    Ok(1)
}
