use crate::{
    Module, ModuleTypes,
    types::{self, FIRST, Map, Space, u16_at, u32_at},
};
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_model::scope::{Nesting, ScopeEdge, scope_edge};
use rayon::prelude::*;
use rustc_hash::FxHashMap;

fn references<const AT: usize>(bytes: &mut [u8], map: &ModuleTypes<'_>, count: usize, space: Space) -> Result<()> {
    ensure!(
        AT <= bytes.len() && count <= bytes.len().saturating_sub(AT) / 4,
        "truncated CodeView symbol type references"
    );
    for n in 0..count {
        let at = AT + n * 4;
        let value = map.remap(u32_at(bytes, at)?, space)?;
        Le::put_at::<u32>(bytes, at, value);
    }
    Ok(())
}

fn procedure_type(id: u32, map: &ModuleTypes<'_>, ids: &types::Records) -> Option<u32> {
    let id = map.remap(id, Space::Id).ok()?;
    if id < FIRST {
        return Some(id);
    }
    let record = ids.get((id - FIRST) as usize)?;
    match u16_at(record, 2).ok()? {
        0x1601 | 0x1602 => u32_at(record, 8).ok(),
        _ => None,
    }
}

fn remap<'a>(bytes: &mut [u8], map: impl Into<ModuleTypes<'a>>, ids: &types::Records) -> Result<()> {
    let map = &map.into();
    use Space::{Id, Type};
    let kind = u16_at(bytes, 2)?;
    match kind {
        0x1146 | 0x1147 | 0x1156 => {
            let id = u32_at(bytes, 28)?;
            // Preserve the procedure and its scope when its item cannot be
            // translated to a function type. 0x0007 is T_NOTTRANS.
            Le::put_at::<u32>(bytes, 28, procedure_type(id, map, ids).unwrap_or(0x0007));
            Le::put_at::<u16>(
                bytes,
                2,
                match kind {
                    0x1146 => 0x110f,
                    0x1147 => 0x1110,
                    _ => 0x1155,
                },
            );
        }
        0x110f | 0x1110 | 0x1155 => references::<28>(bytes, map, 1, Type)?,
        0x1106..=0x1109 | 0x110c | 0x110d | 0x1112 | 0x1113 | 0x112d | 0x113e | 0x1153 => {
            references::<4>(bytes, map, 1, Type)?
        }
        // Some compiler PDBs have no IPI records even though their objects
        // carry S_BUILDINFO. Preserve the symbol with T_NOTTRANS.
        0x114c if map.local.id_start == Some(map.local.records.len()) && u32_at(bytes, 4)? >= FIRST => {
            Le::put_at::<u32>(bytes, 4, 7);
        }
        0x114c | 0x1169 => references::<4>(bytes, map, 1, Id)?,
        0x110b | 0x1111 => references::<8>(bytes, map, 1, Type)?,
        // Clang 24 indirect register locations retain the pointee offset and
        // register while the declared variable type still needs remapping.
        0x1171 => {
            types::cstring_end(bytes, 18)?;
            references::<8>(bytes, map, 1, Type)?;
        }
        0x1177 => {
            // Register/flags, two signed offsets, address range, and gaps.
            // Its address/section relocations were applied by the collector;
            // there are no type or item references in this record.
            ensure!(
                bytes.len() >= 24 && (bytes.len() - 24).is_multiple_of(4),
                "truncated indirect register definition range"
            );
        }
        0x1176 => {
            // S_STATICLOCAL associates a static variable with its enclosing
            // function: two SECREL32 offsets followed by two SECTION indices.
            // All twelve payload bytes are address relocations, not type IDs.
            ensure!(bytes.len() == 16, "invalid static-local association size");
        }
        0x1139 | 0x115e => references::<12>(bytes, map, 1, Type)?,
        0x115a | 0x115b | 0x1168 => {
            let count = u32_at(bytes, 4)? as usize;
            references::<8>(bytes, map, count, Id)?;
        }
        0x114d | 0x115d => references::<12>(bytes, map, 1, Id)?,
        0x114f => Le::put_at::<u16>(bytes, 2, 0x0006),
        // Records containing only registers, addresses, strings or scope offsets.
        0x0006
        | 0x0007 // S_SKIP reserves uninterpreted symbol-table space.
        | 0x0001
        | 0x1012
        | 0x1019
        | 0x1101..=0x1105
        | 0x110e
        | 0x1116
        | 0x1124
        | 0x1125 | 0x1127 // PDB procedure references contain no type index.
        | 0x112c
        | 0x1136..=0x1138
        | 0x113a
        | 0x113c
        | 0x113d
        | 0x113f..=0x1145
        | 0x114e
        | 0x1159 => {}
        // S_GMANPROC and S_LMANPROC name a metadata token, not a type. They
        // stay: an S_END closes the scope they open.
        0x112a | 0x112b => ensure!(bytes.len() >= 42, "truncated managed procedure symbol"),
        // S_SEPCODE: a scope of separated code, its addresses relocated.
        0x1132 => ensure!(bytes.len() >= 32, "truncated separated-code symbol"),
        // A kind with type references this writer does not know (S_POGODATA,
        // say) becomes an S_SKIP of the same size, as lld-link writes it.
        _ => Le::put_at::<u16>(bytes, 2, 0x0007),
    }
    Ok(())
}

pub fn reindex_records(bytes: &mut [u8], map: &Map, ids: &types::Records) -> Result<()> {
    let mut at = 0;
    while at < bytes.len() {
        let len = usize::from(u16_at(bytes, at)?) + 2;
        ensure!(len >= 4, "invalid PDB symbol length");
        let record =
            bytes.get_mut(at..at.checked_add(len).context("symbol overflow")?).context("truncated PDB symbol")?;
        remap(record, map, ids)?;
        at += len;
    }
    Ok(())
}

/// Whether one of a module's symbol subsections starts with an S_OBJNAME,
/// which then names it in the PDB.
pub(crate) fn has_object_name(module: &Module<'_>) -> bool {
    module.codeview_symbols.iter().any(|chunk| chunk.get(2..4) == Some(&0x1101u16.to_le_bytes()[..]))
}

/// Append a module's symbols to its stream. Global data and file-scope
/// S_UDT/S_CONSTANT records go to `globals` instead: the global symbol stream carries them
/// once for the whole PDB, as LLD and MSVC do, rather than in every module
/// that includes the same headers.
pub fn append(
    par: &bald_par::Par,
    out: &mut Vec<u8>,
    globals: &mut Vec<u8>,
    module: &Module<'_>,
    names: &FxHashMap<&str, u32>,
    map: &Map,
    ids: &types::Records,
) -> Result<()> {
    append_keyed(par, out, globals, module, names, map, ids)
}

/// [`append`] with names keyed by any string type.
pub fn append_keyed<'a, K: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    par: &bald_par::Par,
    out: &mut Vec<u8>,
    globals: &mut Vec<u8>,
    module: &Module<'_>,
    names: &FxHashMap<K, impl Copy + Into<u32>>,
    map: impl Into<ModuleTypes<'a>>,
    ids: &types::Records,
) -> Result<()> {
    let start = out.len();
    let drafts = append_drafts(par, out, globals, module, map, ids)?;
    debug_assert!(drafts.iter().all(|&(at, _)| at >= start));
    fill_names(out, module, &drafts, names)
}

/// Fill in the string IDs that `append_drafts` left out.
pub fn fill_names<K: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    out: &mut [u8],
    module: &Module<'_>,
    drafts: &[(usize, usize)],
    names: &FxHashMap<K, impl Copy + Into<u32>>,
) -> Result<()> {
    for &(at, index) in drafts {
        Le::put_at::<u32>(out, at, string_id(module, index, names)?);
    }
    Ok(())
}

/// The ID of the module's symbol name `index`.
pub(crate) fn string_id<K: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    module: &Module<'_>,
    index: usize,
    names: &FxHashMap<K, impl Copy + Into<u32>>,
) -> Result<u32> {
    let (_, _, name) = module.symbol_names.get(index).context("a drafted PDB symbol lost its string")?;
    let id = if name.is_empty() { Some(0) } else { names.get(name.as_str()).copied().map(Into::into) };
    id.context("missing PDB symbol string")
}

/// [`append`], but for the string IDs of the module's `symbol_names`: where
/// each lies in `out`, and which of those it is.
pub fn append_drafts<'a>(
    par: &bald_par::Par,
    out: &mut Vec<u8>,
    globals: &mut Vec<u8>,
    module: &Module<'_>,
    map: impl Into<ModuleTypes<'a>>,
    ids: &types::Records,
) -> Result<Vec<(usize, usize)>> {
    let mut patches: Vec<Patch> =
        module.symbol_names.iter().enumerate().map(|(i, (chunk, at, _))| (*chunk, *at, i)).collect();
    patches.sort_by_key(|&(chunk, at, _)| (chunk, at));
    let context = Converter { map: map.into(), ids, own_name: has_object_name(module) };
    let chunks = &module.codeview_symbols;
    let mut drafts = Vec::with_capacity(patches.len());
    let bytes = chunks.iter().map(Vec::len).fold(0usize, usize::saturating_add);
    if bytes < PARALLEL_BYTES || rayon::current_num_threads() < 2 {
        context.append(out, globals, (None, &mut drafts), 0, chunks, &patches)?;
        return Ok(drafts);
    }
    // One large object's symbols (SQLite's amalgamation: 2 MB in 1,547
    // subsections) were a single worker's job while the others had finished.
    // Scopes never cross a subsection, so runs of them convert on their own;
    // their scope offsets are then rebased to where each run lands.
    let runs = rayon::current_num_threads().saturating_mul(4).min(bytes / RUN_BYTES).max(1);
    let target = bytes.div_ceil(runs);
    let mut bounds = vec![0];
    let mut filled = 0usize;
    for (index, chunk) in chunks.iter().enumerate() {
        filled = filled.saturating_add(chunk.len());
        if filled >= target && index + 1 < chunks.len() {
            bounds.push(index + 1);
            filled = 0;
        }
    }
    bounds.push(chunks.len());
    let pieces = par
        .windows(&bounds, 2)
        .map(|run| {
            let (first, last) = (run[0], run[1]);
            let from = patches.partition_point(|&(chunk, _, _)| chunk < first);
            let to = patches.partition_point(|&(chunk, _, _)| chunk < last);
            let mut piece = Piece::default();
            context.append(
                &mut piece.out,
                &mut piece.globals,
                (Some(&mut piece.openers), &mut piece.drafts),
                first,
                &chunks[first..last],
                &patches[from..to],
            )?;
            Ok(piece)
        })
        .collect::<Vec<Result<Piece>>>();
    let (out_bytes, global_bytes) = pieces.iter().flatten().fold((0usize, 0usize), |(o, g), piece| {
        (o.saturating_add(piece.out.len()), g.saturating_add(piece.globals.len()))
    });
    out.reserve(out_bytes);
    globals.reserve(global_bytes);
    for piece in pieces {
        let piece = piece?;
        let base = out.len();
        out.extend_from_slice(&piece.out);
        let shift = u32::try_from(base)?;
        for (at, nested) in piece.openers {
            // The parent (of a nested scope) and the end are offsets in the run.
            for field in if nested { &[4, 8][..] } else { &[8][..] } {
                let at = base + at + field;
                let value = u32_at(out, at)?.checked_add(shift).context("PDB module symbols are too large")?;
                Le::put_at::<u32>(out, at, value);
            }
        }
        drafts.extend(piece.drafts.into_iter().map(|(at, name)| (base + at, name)));
        globals.extend_from_slice(&piece.globals);
    }
    Ok(drafts)
}

/// Below this many symbol bytes a module converts on one worker.
const PARALLEL_BYTES: usize = 256 << 10;
/// The least symbol bytes a parallel run is given.
const RUN_BYTES: usize = 32 << 10;

/// One run of subsections converted apart: its records, its global-only
/// records, and each scope opener's offset with whether it has a parent.
#[derive(Default)]
struct Piece {
    out: Vec<u8>,
    globals: Vec<u8>,
    openers: Vec<(usize, bool)>,
    drafts: Vec<(usize, usize)>,
}

/// A name patch: subsection, offset in it, and the name's place among the
/// module's.
type Patch = (usize, usize, usize);

/// Where each name is to be filled in, and its place among the module's.
type Drafts = Vec<(usize, usize)>;

struct Converter<'a> {
    map: ModuleTypes<'a>,
    ids: &'a types::Records,
    own_name: bool,
}

impl Converter<'_> {
    /// Convert `chunks`, the module's subsections from `first` on, with
    /// `patches`, the name patches of those subsections in order.
    fn append(
        &self,
        out: &mut Vec<u8>,
        globals: &mut Vec<u8>,
        (mut openers, drafts): (Option<&mut Vec<(usize, bool)>>, &mut Drafts),
        first: usize,
        chunks: &[Vec<u8>],
        patches: &[Patch],
    ) -> Result<()> {
        let mut patches = patches.iter().peekable();
        for (chunk_index, chunk) in (first..).zip(chunks) {
            let mut scopes: Vec<(usize, Nesting)> = Vec::new();
            let mut input_at = 0;
            for record in types::record_iter(chunk) {
                let record = record?;
                let original_kind = u16_at(record, 2)?;
                // Without its own leading object name the module has one the
                // writer supplied: drop any other.
                if original_kind == 0x1101 && !self.own_name {
                    input_at += record.len();
                    continue;
                }
                // A large module has millions of small symbols: convert each
                // where the stream gets it.
                let here = out.len();
                out.extend_from_slice(record);
                let bytes = &mut out[here..];
                remap(bytes, self.map, self.ids)?;
                while patches.peek().is_some_and(|&&(chunk, at, _)| (chunk, at) < (chunk_index, input_at)) {
                    patches.next();
                }
                while patches
                    .peek()
                    .is_some_and(|&&(chunk, at, _)| chunk == chunk_index && at < input_at + record.len())
                {
                    let &(_, offset, name) = patches.next().unwrap();
                    let field = offset - input_at;
                    u32_at(bytes, field)?;
                    Le::put_at::<u32>(bytes, field, 0);
                    // No kind with such a field goes to the globals.
                    drafts.push((here + field, name));
                }
                let kind = u16_at(bytes, 2)?;
                let global_only =
                    matches!(kind, 0x110d | 0x1113) || scopes.is_empty() && matches!(kind, 0x1107 | 0x1108);
                let padded = record.len().next_multiple_of(4);
                let size = u16::try_from(padded - 2).map_err(|e| int_context(e, "PDB symbol record is too large"));
                match scope_edge(kind) {
                    Some(ScopeEdge::Opens(nesting)) => {
                        u32_at(bytes, 8)?;
                        Le::put_at::<u32>(bytes, 4, u32::try_from(scopes.last().map_or(0, |&(at, _)| at))?);
                        Le::put_at::<u32>(bytes, 8, 0);
                        if matches!(kind, 0x1102 | 0x110f | 0x1110 | 0x1155) {
                            u32_at(bytes, 12)?;
                            Le::put_at::<u32>(bytes, 12, 0);
                        }
                        Le::put_at::<u16>(bytes, 0, size?);
                        if let Some(openers) = openers.as_deref_mut() {
                            openers.push((here, !scopes.is_empty()));
                        }
                        scopes.push((here, nesting));
                    }
                    Some(ScopeEdge::Closes(nesting)) => {
                        let (start, opener) = scopes.pop().context("unbalanced CodeView symbol scope end")?;
                        ensure!(nesting == opener, "mismatched CodeView symbol scope end");
                        Le::put_at::<u16>(bytes, 0, size?);
                        Le::put_at::<u32>(out, start + 8, u32::try_from(here)?);
                    }
                    None => Le::put_at::<u16>(bytes, 0, size?),
                }
                if padded != record.len() {
                    out.resize(here + padded, 0);
                }
                if global_only {
                    globals.extend_from_slice(&out[here..]);
                    out.truncate(here);
                }
                input_at += record.len();
            }
            ensure!(scopes.is_empty(), "unclosed CodeView symbol scope");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Index;

    fn record(kind: u16, size: usize) -> Vec<u8> {
        let mut bytes = vec![0; size];
        Le::put_at::<u16>(&mut bytes, 0, (size - 2) as u16);
        Le::put_at::<u16>(&mut bytes, 2, kind);
        bytes
    }

    /// A module of many subsections, each a procedure with a nested block,
    /// a global-only constant and a name patch, converts in parallel runs
    /// to what one serial pass makes.
    #[test]
    fn parallel_runs_match_one_serial_pass() {
        let mut module = Module::default();
        let mut names = FxHashMap::default();
        names.insert("first", 11u32);
        names.insert("second", 22u32);
        while module.codeview_symbols.iter().map(Vec::len).sum::<usize>() < 2 * PARALLEL_BYTES {
            let index = module.codeview_symbols.len();
            let mut chunk = Vec::new();
            for _ in 0..1 + index % 3 {
                let mut proc = record(0x1110, 44);
                Le::put_at::<u32>(&mut proc, 4, 0xdead);
                Le::put_at::<u32>(&mut proc, 12, 0xbeef);
                Le::put_at::<u32>(&mut proc, 28, 0x74);
                let at = chunk.len() + 32;
                module.symbol_names.push((index, at, ["first", "second", ""][index % 3].to_owned()));
                chunk.extend_from_slice(&proc);
                chunk.extend_from_slice(&record(0x1103, 22 + index % 4));
                chunk.extend_from_slice(&record(0x0006, 4));
                chunk.extend_from_slice(&record(0x0006, 4));
            }
            chunk.extend_from_slice(&record(0x1107, 12 + index % 2));
            module.codeview_symbols.push(chunk);
        }
        let map = Map::default();
        let ids = types::Records::default();
        let mut serial = (vec![4, 0, 0, 0], Vec::new());
        let patches: Vec<Patch> =
            module.symbol_names.iter().enumerate().map(|(i, (chunk, at, _))| (*chunk, *at, i)).collect();
        let mut drafts = Vec::new();
        Converter { map: (&map).into(), ids: &ids, own_name: false }
            .append(&mut serial.0, &mut serial.1, (None, &mut drafts), 0, &module.codeview_symbols, &patches)
            .unwrap();
        fill_names(&mut serial.0, &module, &drafts, &names).unwrap();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        let mut parallel = (vec![4, 0, 0, 0], Vec::new());
        bald_test_support_par::install(&pool, |par| {
            append_keyed(par, &mut parallel.0, &mut parallel.1, &module, &names, &map, &ids)
        })
        .unwrap();
        assert_eq!(parallel, serial);
        // Every block's parent is its procedure; every end follows its opener.
        assert!(u32_at(&serial.0, 4 + 8).unwrap() > 4);
    }

    #[test]
    fn indirect_register_locations_preserve_offsets_ranges_and_gaps() {
        let map = Map::embedded(vec![Index { space: Space::Type, value: FIRST + 7 }]);
        let mut variable = record(0x1171, 24);
        Le::put_at::<u32>(&mut variable, 4, (-32i32) as u32);
        Le::put_at::<u32>(&mut variable, 8, FIRST);
        Le::put_at::<u32>(&mut variable, 12, 8);
        Le::put_at::<u16>(&mut variable, 16, 335); // RSP
        variable[18..24].copy_from_slice(b"value\0");
        let mut expected = variable.clone();
        Le::put_at::<u32>(&mut expected, 8, FIRST + 7);
        remap(&mut variable, &map, &types::Records::default()).unwrap();
        assert_eq!(variable, expected);
        let mut range = record(0x1177, 28);
        Le::put_at::<u16>(&mut range, 4, 335);
        Le::put_at::<u32>(&mut range, 8, (-32i32) as u32);
        Le::put_at::<u32>(&mut range, 12, 8);
        Le::put_at::<u32>(&mut range, 16, 0x2460);
        Le::put_at::<u16>(&mut range, 20, 3);
        Le::put_at::<u16>(&mut range, 22, 90);
        Le::put_at::<u16>(&mut range, 24, 5);
        Le::put_at::<u16>(&mut range, 26, 2);
        let expected = range.clone();
        remap(&mut range, &map, &types::Records::default()).unwrap();
        assert_eq!(range, expected);
        for size in [4, 20, 23, 25, 27] {
            assert!(remap(&mut record(0x1177, size), &map, &types::Records::default()).is_err());
        }
    }

    #[test]
    fn static_local_associations_preserve_both_relocated_addresses() {
        let mut association = record(0x1176, 16);
        Le::put_at::<u32>(&mut association, 4, 0x102030);
        Le::put_at::<u32>(&mut association, 8, 0x405060);
        Le::put_at::<u16>(&mut association, 12, 2);
        Le::put_at::<u16>(&mut association, 14, 1);
        let expected = association.clone();
        remap(&mut association, &Map::default(), &types::Records::default()).unwrap();
        assert_eq!(association, expected);
        for size in [4, 12, 15, 17, 20] {
            assert!(remap(&mut record(0x1176, size), &Map::default(), &types::Records::default()).is_err());
        }
    }

    #[test]
    fn procedure_and_hotpatch_ids_use_the_merged_item_stream() {
        let map = Map::embedded(vec![Index { space: Space::Id, value: FIRST + 1 }]);
        let mut id = record(0x1601, 16);
        Le::put_at::<u32>(&mut id, 8, FIRST + 42);
        let mut ids = types::Records::default();
        ids.push(&record(0x1605, 12)).unwrap();
        ids.push(&id).unwrap();
        let mut proc = record(0x1147, 44);
        Le::put_at::<u32>(&mut proc, 28, FIRST);
        remap(&mut proc, &map, &ids).unwrap();
        assert_eq!(u16_at(&proc, 2).unwrap(), 0x1110);
        assert_eq!(u32_at(&proc, 28).unwrap(), FIRST + 42);
        let mut hotpatch = record(0x1169, 12);
        Le::put_at::<u32>(&mut hotpatch, 4, FIRST);
        remap(&mut hotpatch, &map, &ids).unwrap();
        assert_eq!(u32_at(&hotpatch, 4).unwrap(), FIRST + 1);
    }

    #[test]
    fn rejects_missing_wrong_namespace_and_truncated_symbol_types() {
        let mut local = record(0x113e, 12);
        Le::put_at::<u32>(&mut local, 4, FIRST);
        assert!(remap(&mut local, &Map::default(), &types::Records::default()).is_err());
        let map = Map::embedded(vec![Index { space: Space::Id, value: FIRST }]);
        assert!(remap(&mut local, &map, &types::Records::default()).is_err());
        assert!(remap(&mut record(0x1110, 12), &Map::default(), &types::Records::default()).is_err());
        // An unknown kind (here S_POGODATA) is skipped, as lld-link skips it.
        let mut pogo = record(0x115c, 16);
        Le::put_at::<u32>(&mut pogo, 4, FIRST);
        remap(&mut pogo, &Map::default(), &types::Records::default()).unwrap();
        assert_eq!(u16_at(&pogo, 2).unwrap(), 0x0007);
        assert_eq!(u32_at(&pogo, 4).unwrap(), FIRST);
    }

    #[test]
    fn rebuilds_nested_scope_offsets_and_rejects_unbalanced_scopes() {
        let mut input = record(0x1101, 12); // the object's own name, kept
        input.extend(record(0x1110, 44)); // procedure
        input.extend(record(0x1103, 24)); // block
        input.extend(record(0x0006, 4));
        input.extend(record(0x0006, 4));
        let mut module = Module { name: "scope.obj".into(), codeview_symbols: vec![input], ..Module::default() };
        let mut output = vec![0; 32]; // existing signature and symbol records
        bald_test_support_par::par(|par| {
            append(
                par,
                &mut output,
                &mut Vec::new(),
                &module,
                &FxHashMap::<&str, u32>::default(),
                &Map::default(),
                &types::Records::default(),
            )
        })
        .unwrap();
        assert_eq!(&output[32..44], &record(0x1101, 12)[..]);
        assert_eq!(u32_at(&output, 44 + 4).unwrap(), 0);
        assert_eq!(u32_at(&output, 44 + 8).unwrap(), 116);
        assert_eq!(u32_at(&output, 88 + 4).unwrap(), 44);
        assert_eq!(u32_at(&output, 88 + 8).unwrap(), 112);
        // S_SEPCODE opens a scope of its own, as in MSVC's objects.
        let mut separated = record(0x1110, 44);
        separated.extend(record(0x1132, 32));
        separated.extend(record(0x0006, 4));
        separated.extend(record(0x0006, 4));
        module.codeview_symbols.push(separated);
        let mut output = Vec::new();
        bald_test_support_par::par(|par| {
            append(
                par,
                &mut output,
                &mut Vec::new(),
                &module,
                &FxHashMap::<&str, u32>::default(),
                &Map::default(),
                &types::Records::default(),
            )
        })
        .unwrap();
        let at = 12 + 44 + 24 + 8;
        assert_eq!(u32_at(&output, at + 8).unwrap() as usize, at + 80);
        assert_eq!(u32_at(&output, at + 44 + 4).unwrap() as usize, at);
        assert_eq!(u32_at(&output, at + 44 + 8).unwrap() as usize, at + 76);
        module.codeview_symbols.pop();
        module.codeview_symbols[0].truncate(12 + 44 + 24);
        assert!(
            bald_test_support_par::par(|par| append(
                par,
                &mut vec![],
                &mut vec![],
                &module,
                &FxHashMap::<&str, u32>::default(),
                &Map::default(),
                &types::Records::default()
            ))
            .is_err()
        );
        module.codeview_symbols[0] = record(0x0006, 4);
        assert!(
            bald_test_support_par::par(|par| append(
                par,
                &mut vec![],
                &mut vec![],
                &module,
                &FxHashMap::<&str, u32>::default(),
                &Map::default(),
                &types::Records::default()
            ))
            .is_err()
        );
    }
}
