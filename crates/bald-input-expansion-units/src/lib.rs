#![forbid(unsafe_code)]

pub mod archive;
pub mod kind;
mod pending;
use anyhow::Result;
use bald_input_archive::HeaderOffset;
use bald_input_archive::lto::{LiteralName, parts};
use bald_input_binary_object::{binary_object, mapped_binary_object};
use bald_input_cache_format::Key;
use bald_input_cache_state as cache;
use bald_input_expansion_group::RawGroup;
use bald_input_expansion_group::path::FilePath;
use bald_input_load::{InputContext, InputTime, mmap_resolved_input};
use bald_input_parse::{parse_object, parse_object_or_lto};
use bald_input_scan::{MemberScan, scan_member_retained};
use bald_input_storage::LinkStorage;
#[cfg(test)]
use bald_input_types::MemberSymbols;
use bald_input_types::{LtoUnit, MemberUnit, RawInput};
/// An LTO unit for bitcode `scan` describes.
pub fn lto_unit<'link, const LAZY: bool>(
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    scan: MemberScan<'link>,
    (archive_name_len, rank): (u32, u32),
) -> RawInput<'link> {
    let offset = (archive_name_len != 0)
        .then(|| parts(LiteralName(name), archive_name_len as usize))
        .flatten()
        .map(|(_, _, offset)| offset);
    lto_unit_at::<LAZY>(storage, name, data, scan, (archive_name_len, rank), offset)
}

/// The parser pairs each member with its physical header. Its display name
/// never participates in selecting an offset.
fn lto_unit_at<'link, const LAZY: bool>(
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    scan: MemberScan<'link>,
    (archive_name_len, rank): (u32, u32),
    archive_offset: Option<HeaderOffset>,
) -> RawInput<'link> {
    RawInput::Lto(storage.with_arena(|arena| {
        arena.boxed_no_drop(LtoUnit {
            read_until: 0,
            has_object_only: scan.has_object_only,
            grouped: false.into(),
            name,
            archive_name_len,
            archive_offset: archive_offset.and_then(|at| std::num::NonZeroU64::new(at.get() as u64)),
            rank,
            data,
            syms: scan.summary_known().then(|| scan.symbols.rows()),
            meta: scan.symbols.metadata(),
            lazy: LAZY,
        })
    }))
}
/// A unit that joins the link only if it defines something still needed.
fn lazy_unit<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    (archive_name_len, rank): (u32, u32),
) -> Result<RawInput<'link>> {
    lazy_indexed_unit_at(par, storage, name, data, (archive_name_len, rank), None, None)
}
/// A physical archive offset is retained only for members proven to be IR.
fn lazy_indexed_unit_at<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    (archive_name_len, rank): (u32, u32),
    archive_offset: Option<HeaderOffset>,
    indexed: Option<(&bald_input_archive_index::Index<'link>, HeaderOffset)>,
) -> Result<RawInput<'link>> {
    let scan = scan_member_retained(par, storage, name, data)?;
    Ok(lazy_scanned_unit_at(par, storage, name, data, (archive_name_len, rank), archive_offset, (indexed, scan)))
}
fn lazy_scanned_unit_at<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    name: &'link str,
    data: &'link [u8],
    (archive_name_len, rank): (u32, u32),
    archive_offset: Option<HeaderOffset>,
    (indexed, mut scan): (Option<(&bald_input_archive_index::Index<'link>, HeaderOffset)>, MemberScan<'link>),
) -> RawInput<'link> {
    if let Some((index, offset)) = indexed {
        scan = indexed_summary(storage, scan, index.names(par, offset.get()));
    }
    if scan.is_lto() {
        return lto_unit_at::<true>(storage, name, data, scan, (archive_name_len, rank), archive_offset);
    }
    RawInput::Member(storage.with_arena(|arena| {
        arena.boxed_no_drop(MemberUnit {
            grouped: false.into(),
            has_deplibs: scan.has_deplibs,
            name,
            archive_name_len,
            rank,
            read_until: rank.into(),
            data,
            symbols: scan.symbols,
        })
    }))
}

/// A demotion changes both ways extraction can read a row's kind. Copy
/// only on the first omitted definition and publish the two slices together.
fn indexed_summary<'link>(storage: &'link LinkStorage, scan: MemberScan<'link>, names: &[&[u8]]) -> MemberScan<'link> {
    use bald_input_types::LazySym;
    let original = scan.symbols.rows();
    // Avoid sorting when the index lists every definition in native order.
    if original.iter().filter(|s| s.kind().is_definition()).map(LazySym::name).eq(names.iter().copied()) {
        return scan;
    }
    let mut names = names.to_vec();
    names.sort_unstable();
    let unindexed =
        |symbol: &LazySym<'_>| symbol.kind().is_definition() && names.binary_search(&symbol.name()).is_err();
    MemberScan { symbols: scan.symbols.demote(storage, unindexed), ..scan }
}

/// An object, or bitcode for an unconditional LTO unit.
#[inline]
fn eager_unit<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    recorder: cache::CacheRecorder<'link>,
    name: &'link str,
    data: &'link [u8],
    cache_key: Option<Key<'link>>,
    (archive_name_len, rank): (u32, u32),
) -> Result<RawInput<'link>> {
    eager_unit_at(par, storage, recorder, name, data, cache_key, (archive_name_len, rank), None)
}
/// Unconditional IR members retain the same identity as lazy occurrences.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub(crate) fn eager_unit_at<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    recorder: cache::CacheRecorder<'link>,
    name: &'link str,
    data: &'link [u8],
    cache_key: Option<Key<'link>>,
    (archive_name_len, rank): (u32, u32),
    archive_offset: Option<HeaderOffset>,
) -> Result<RawInput<'link>> {
    Ok(match parse_object_or_lto(par, storage, recorder, name, data, cache_key)? {
        Some(object) => {
            object.origin = (object.origin).with_archive_name_len(archive_name_len).with_rank(rank);
            RawInput::Object(object)
        }
        None => {
            let scan = scan_member_retained(par, storage, name, data)?;
            lto_unit_at::<false>(storage, name, data, scan, (archive_name_len, rank), archive_offset)
        }
    })
}

/// A --start-lib object stays lazy; archives and DSOs retain their usual mode.
pub fn lazy_object<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    path: &'link str,
    data: &'link [u8],
    rank: u32,
) -> Result<RawGroup<'link>> {
    if input_context.lld() {
        input_context.member_targets.observe(data);
    }
    Ok(RawGroup::One(lazy_unit(par, input_context.storage(), path, data, (0, rank))?, data.len() as u64))
}

/// Wrap binary data as a machine-neutral object with _binary_<name> symbols.
pub fn binary_input<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    path: FilePath<'link>,
    rank: u32,
    position: usize,
) -> Result<RawGroup<'link>> {
    binary_input_at(par, input_context, path, rank, position, false)
}

/// Keep the spelling used for the _binary_ symbols separate from the
/// backing file. Reproduction archives redirect reads to stored copies.
/// GNU remaps a library before searching. LLD remaps the resulting path.
pub fn binary_input_at<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    path: FilePath<'link>,
    rank: u32,
    position: usize,
    resolved: bool,
) -> Result<RawGroup<'link>> {
    use bald_input_expansion_group::path::{note_remap, opening_path};
    let mapped = if input_context.lld() {
        input_context.remap_path_at(path.as_path(), position)
    } else if let Some(mapped) = opening_path(input_context, path.as_path(), resolved, position) {
        mapped
    } else {
        return Ok(RawGroup::Many(Vec::new(), 0));
    };
    note_remap(input_context, path.as_path(), &mapped);
    let (data, _) = mmap_resolved_input(par, input_context, &mapped, (true, None), true, position)?;
    let storage = input_context.storage();
    bald_dso_interface_reads::note_raw(input_context.cache_recorder(), data);
    // The file's bytes are mapped behind the headers, not copied.
    let obj = mapped_binary_object(storage, path.as_path(), data)
        .unwrap_or_else(|| binary_object(storage, path.as_path(), data));
    let path = path.name(storage);
    let object = parse_object(par, storage, path, obj)?;
    object.origin = object.origin.with_rank(rank);
    object.name_flags = object.name_flags.with_binary_root(!input_context.lld());
    Ok(RawGroup::One(RawInput::Object(object), obj.len() as u64))
}

pub fn expand_object<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    path: &'link str,
    data: &'link [u8],
    time: InputTime,
    rank: u32,
    cacheable: bool,
) -> Result<RawGroup<'link>> {
    let recorder = input_context.cache_recorder();
    let key = (cacheable && recorder.is_enabled()).then_some(Key {
        path,
        mtime_ns: time.time.mtime_ns,
        stamp: time.time.stamp,
        racy: time.racy,
    });
    let unit = eager_unit(par, input_context.storage(), recorder, path, data, key, (0, rank))?;
    Ok(RawGroup::One(unit, data.len() as u64))
}

#[test]
fn opaque_proxy_symbols_are_not_an_empty_lto_summary() {
    use bald_input_scan::Summary;
    use bald_input_types::LazySym;
    let storage = LinkStorage::new();
    let proxy = [LazySym::StrongDef(b"proxy")];
    for (summary, symbols, expected) in [
        (Summary::KnownLto, MemberSymbols::EMPTY, Some(0)),
        (Summary::KnownLto, MemberSymbols::checked(&proxy, &[]), Some(1)),
        (Summary::OpaqueLto, MemberSymbols::checked(&proxy, &[]), None),
    ] {
        let scan = MemberScan { symbols, summary, has_deplibs: false, has_object_only: true };
        let RawInput::Lto(unit) = lto_unit::<true>(&storage, "unit", &[], scan, (0, 0)) else { unreachable!() };
        assert_eq!(unit.syms.map(<[_]>::len), expected);
        assert!(unit.has_object_only);
    }
}

#[test]
fn demotion_updates_cached_and_materialized_kinds_together() {
    use bald_input_scan::Summary;
    use bald_input_types::{GsymMeta, LazyKind, LazySym};
    let storage = LinkStorage::new();
    let rows = [
        LazySym::StrongDef(b"keep"),
        LazySym::Common(b"common"),
        LazySym::Def(b"weak"),
        LazySym::StrongDef(b"ir"),
        LazySym::StrongUndef(b"missing"),
    ];
    let mut meta =
        rows.map(|row| GsymMeta { h: 0, c: 0, len: row.name().len() as u32, flags: 0 }.with_kind(row.kind()));
    meta[0].flags |= GsymMeta::PLAIN_NATIVE_MEMBER;
    meta[3].flags |= GsymMeta::PLUGIN_IR_DEFINITION;
    for metadata in [meta.as_slice(), &[]] {
        let scan = MemberScan {
            symbols: MemberSymbols::checked(&rows, metadata),
            summary: Summary::KnownLto,
            has_deplibs: true,
            has_object_only: true,
        };
        let unchanged = indexed_summary(&storage, scan, &[b"keep", b"common", b"weak", b"ir"]);
        assert!(std::ptr::eq(unchanged.symbols.rows(), rows.as_slice()));
        assert!(std::ptr::eq(unchanged.symbols.metadata(), metadata));
        let result = indexed_summary(&storage, scan, &[b"keep"]);
        assert_eq!(result.symbols.metadata().len(), metadata.len());
        assert!(result.has_object_only && result.has_deplibs && result.is_lto());
        for (i, row) in result.symbols.rows().iter().enumerate() {
            let expected = if (1..=3).contains(&i) { LazyKind::WeakUndef } else { rows[i].kind() };
            assert_eq!(row.kind(), expected);
            assert_eq!(result.symbols.kind(i), Some(expected));
            assert_eq!(row.name(), rows[i].name());
        }
        if !metadata.is_empty() {
            assert_eq!(result.symbols.metadata()[0].flags & GsymMeta::PLAIN_NATIVE_MEMBER, 0);
            assert_ne!(result.symbols.metadata()[3].flags & GsymMeta::PLUGIN_IR_DEFINITION, 0);
        }
    }
}
