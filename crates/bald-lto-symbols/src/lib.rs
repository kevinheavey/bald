pub mod groups;
pub mod initial_bindings;
pub mod lld;
pub mod order;
pub mod references;

use anyhow::Result;
use bald_input_parse::parse_object;
use bald_input_scan::scan_member_retained;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, MemberUnit, RawInput};
use bald_lto_wrap::constrain_visibility;
use bald_resolve_types::merge_visibility;
use rustc_hash::FxHashMap;
use std::sync::atomic::Ordering;

/// Apply IR visibility even when the backend removed every reference carrying
/// it or a native definition preempted the IR definition. Unchanged objects
/// retain their original storage and parse metadata. An undefined reference to
/// a name in `gnu_wrap` means its `__wrap_` name, so `foo`'s visibility does
/// not apply to it.
pub fn apply_bindings<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    raw: &mut [RawInput<'link>],
    visibility: &FxHashMap<Vec<u8>, u8>,
    gnu_wrap: &[String],
    strong: &[&[u8]],
    weak: Option<&rustc_hash::FxHashSet<&[u8]>>,
) -> Result<()> {
    let promote: rustc_hash::FxHashSet<_> =
        weak.into_iter().flat_map(|weak| strong.iter().copied().filter(|name| weak.contains(name))).collect();
    if visibility.is_empty() && promote.is_empty() {
        return Ok(());
    }
    let gnu_wrap: rustc_hash::FxHashSet<_> = gnu_wrap.iter().map(String::as_bytes).collect();
    for unit in raw {
        let Some(native) = Native::from_input(unit) else { continue };
        let data = native.data();
        let mut rewritten = if visibility.is_empty() {
            None
        } else {
            constrain_visibility(data, |name, defined, current| match visibility.get(name) {
                Some(&extra) if defined || !gnu_wrap.contains(name) => merge_visibility(current, extra),
                _ => current,
            })
        };
        if !promote.is_empty()
            && let Some(strengthened) =
                bald_lto_wrap::strengthen_references(rewritten.as_deref().unwrap_or(data), |name| {
                    promote.contains(name)
                })
        {
            rewritten = Some(strengthened);
        }
        let Some(data) = rewritten else { continue };
        *unit = native.rewrite(par, storage, data)?;
    }
    Ok(())
}

enum Native<'link> {
    Object(FileRef<'link>),
    Member(&'link MemberUnit<'link>),
}

impl<'link> Native<'link> {
    fn from_input(unit: &RawInput<'link>) -> Option<Self> {
        match *unit {
            RawInput::Object(object) => Some(Self::Object(object)),
            RawInput::Member(member) => Some(Self::Member(member)),
            RawInput::Lto(_) | RawInput::Dso(_) => None,
        }
    }

    fn data(&self) -> &'link [u8] {
        match self {
            Self::Object(object) => object.data,
            Self::Member(member) => member.data,
        }
    }

    fn rewrite(self, par: &bald_par::Par, storage: &'link LinkStorage, data: Vec<u8>) -> Result<RawInput<'link>> {
        match self {
            Self::Object(object) => rewritten_object(par, storage, object, data),
            Self::Member(member) => rewritten_member(par, storage, member, data, None),
        }
    }
}

fn rewritten_object<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    original: FileRef<'link>,
    data: Vec<u8>,
) -> Result<RawInput<'link>> {
    // The parser returns a fresh link-owned object. Restore the original
    // origin before sharing it, without copying its metadata into the arena again.
    let parsed = parse_object(par, storage, original.name, storage.retain(data))?;
    bald_input_parse_object_only::preserve_native_payload(parsed, original);
    parsed.origin = original.origin;
    Ok(RawInput::Object(parsed))
}

fn rewritten_member<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    original: &MemberUnit<'link>,
    data: Vec<u8>,
    has_deplibs: Option<bool>,
) -> Result<RawInput<'link>> {
    let data = storage.retain(data).as_slice();
    let summary = scan_member_retained(par, storage, original.name, data)?;
    let symbols = retained_catalog(storage, original, summary.symbols);
    Ok(storage.with_arena(|arena| {
        RawInput::Member(arena.boxed_no_drop(MemberUnit {
            data,
            symbols,
            grouped: original.grouped.load(Ordering::Relaxed).into(),
            read_until: original.read_until.load(Ordering::Relaxed).into(),
            has_deplibs: has_deplibs.unwrap_or(summary.has_deplibs),
            ..*original
        }))
    }))
}

/// Byte rewrites must retain the pre-codegen lazy catalog's settled-name
/// exclusions. Re-scanning the full symbol table would reopen those names.
fn retained_catalog<'link>(
    storage: &'link LinkStorage,
    original: &MemberUnit<'link>,
    summary: bald_input_types::MemberSymbols<'link>,
) -> bald_input_types::MemberSymbols<'link> {
    let symbols = summary.lazy();
    use bald_input_types::LazySym;
    if original.symbols.lazy().len() == symbols.len() {
        return summary;
    }
    let definitions: rustc_hash::FxHashSet<_> =
        original.symbols.rows().iter().filter(|symbol| symbol.kind().is_definition()).map(LazySym::name).collect();
    let retained = |symbol: &LazySym<'_>| !symbol.kind().is_definition() || definitions.contains(symbol.name());
    if symbols.iter().all(retained) {
        return summary;
    }
    summary.filtered(storage, retained)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InputKind {
    Ordinary,
    Mixed,
    Opaque,
}

/// Opaque bitcode needs plugin claims, regardless of any native payload.
pub fn classify(raw: &[RawInput<'_>]) -> InputKind {
    let mut kind = InputKind::Ordinary;
    for unit in raw {
        if let RawInput::Lto(unit) = unit {
            if unit.syms.is_none() && bald_input_scan::is_bitcode(unit.data) {
                return InputKind::Opaque;
            }
            if unit.has_object_only {
                kind = InputKind::Mixed;
            }
        }
    }
    kind
}
