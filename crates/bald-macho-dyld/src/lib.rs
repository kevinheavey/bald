//! Encoders for the `LC_DYLD_INFO` metadata streams: ULEB/SLEB integers, the
//! rebase opcode program, the bind opcode program, and the export trie. dyld
//! interprets these at load time to slide internal pointers (rebase), resolve
//! imports (bind), and answer `dlsym`/two-level lookups (exports).

use bald_binary_write::write_uleb128 as uleb;
use bald_macho_chain_encoding::{DiagnosticResult, unsupported};
use bald_macho_opcodes::{Bind, Rebase, Unencodable, WeakBind, put_binds, put_rebases, put_weak_binds};
use bald_macho_trie_node::{Node, Terminal, export_flags, fixed_size, lay_out, put_node, put_nodes, uleb_size};
use bald_macho_types::{
    EXPORT_SYMBOL_FLAGS_KIND_ABSOLUTE, EXPORT_SYMBOL_FLAGS_KIND_REGULAR, EXPORT_SYMBOL_FLAGS_KIND_THREAD_LOCAL,
};
use rayon::prelude::*;

#[cold]
fn unencodable<T>(what: Unencodable) -> DiagnosticResult<T> {
    Err(unsupported(match what {
        Unencodable::Segment(raw) => format!(
            "a pointer in segment {raw} needs a rebase or bind, but the classic dyld \
             opcodes name only segments 0 to 15; target a release with chained fixups"
        ),
        Unencodable::Library(n) => format!("classic bind ordinal {n} does not fit a special immediate"),
    }))
}

/// Distance between consecutive pointer rebases in the target image.
#[derive(Clone, Copy)]
pub enum PointerWidth {
    Bits32 = 4,
    Bits64 = 8,
}

/// Encode a rebase opcode stream for a set of pointer locations. All are
/// REBASE_TYPE_POINTER; sort by (seg, offset) and count consecutive pointers.
pub fn encode_rebase(rebases: Vec<Rebase>) -> DiagnosticResult<Vec<u8>> {
    encode_rebase_for_width(rebases, PointerWidth::Bits64)
}

pub fn encode_rebase_for_width(mut rebases: Vec<Rebase>, width: PointerWidth) -> DiagnosticResult<Vec<u8>> {
    rebases.sort_by_key(|r| (r.seg, r.seg_off));
    let Some((first, rest)) = rebases.split_first() else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    if let Err(what) = put_rebases(&mut out, first, rest, width as u64) {
        return unencodable(what);
    }
    Ok(out)
}

/// Encode a bind opcode stream (non-lazy binds; one DO_BIND per location).
pub fn encode_bind(binds: &[Bind]) -> DiagnosticResult<Vec<u8>> {
    if binds.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    if let Err(what) = put_binds(&mut out, binds) {
        return unencodable(what);
    }
    Ok(out)
}

/// Encode the weak-bind opcode stream. dyld merges the streams of all images
/// by symbol name, so bindings and strong-definition notifications share
/// one name order. Notifications have no location to bind.
pub fn encode_weak_bind(mut binds: Vec<WeakBind>, strong_definitions: &[&[u8]]) -> DiagnosticResult<Vec<u8>> {
    if binds.is_empty() && strong_definitions.is_empty() {
        return Ok(Vec::new());
    }
    // Each location needs two opcodes and at least one ULEB byte.
    // Leave room for a second byte and the initial symbol and type.
    let mut out = Vec::with_capacity(8 + 4 * binds.len());
    let mut strong = strong_definitions.to_vec();
    strong.sort_unstable();
    strong.dedup();
    binds.sort_by(|a, b| (&a.name, a.seg, a.seg_off).cmp(&(&b.name, b.seg, b.seg_off)));
    if let Err(what) = put_weak_binds(&mut out, &binds, &strong) {
        return unencodable(what);
    }
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ExportKind {
    Regular = EXPORT_SYMBOL_FLAGS_KIND_REGULAR as u8,
    ThreadLocal = EXPORT_SYMBOL_FLAGS_KIND_THREAD_LOCAL as u8,
    Absolute = EXPORT_SYMBOL_FLAGS_KIND_ABSOLUTE as u8,
}

/// A symbol to export: an image offset, raw absolute value or re-export ordinal.
pub struct Export<'a> {
    pub name: &'a [u8],
    pub addr: u64,
    pub weak: bool,
    pub kind: ExportKind,
    /// Re-export import name, empty when unchanged. `addr` is the source
    /// dylib's ordinal; a nonempty name implements a renamed `-alias`.
    pub reexport: Option<&'a [u8]>,
}

// The trie is a prefix tree over export names. Each node optionally carries
// terminal info (flags + address ULEB for names that end there) and a list of
// (edge-substring, child-node-offset) branches. Offsets are absolute within
// the trie blob. All nodes except the root follow their children, so the
// widths of their offsets are known when laying out the parent.

pub fn encode_exports_reusing(
    par: &bald_par::Par,
    exports: Vec<Export<'_>>,
    reuse: Option<&bald_relink_reuse::Session>,
    slotted: bool,
) -> Vec<u8> {
    let encode =
        |par, exports| if slotted { encode_exports_slotted(par, exports) } else { encode_exports(par, exports) };
    let Some(session) = reuse else {
        return encode(par, exports);
    };
    let mut key = bald_relink_reuse::Key::default();
    key.bytes(b"macho-export-trie-postorder");
    key.word(u64::from(slotted));
    key.word(exports.len() as u64);
    for export in &exports {
        key.bytes(export.name);
        key.word(export.addr);
        key.word(u64::from(export.weak));
        key.word(u64::from(export.kind == ExportKind::ThreadLocal));
        key.word(u64::from(export.kind == ExportKind::Absolute));
        key.word(u64::from(export.reexport.is_some()));
        if let Some(name) = export.reexport {
            key.bytes(name);
        }
    }
    session
        .generate_export_metadata(key.finish(), || Ok::<_, std::convert::Infallible>(encode(par, exports)))
        .unwrap()
        .to_vec()
}

pub fn encode_exports(par: &bald_par::Par, exports: Vec<Export<'_>>) -> Vec<u8> {
    if exports.is_empty() {
        return Vec::new();
    }
    encode_exports_in(par, exports, false)
}

/// The bytes a patchable trie's root takes at its start, whatever it holds
/// ([`encode_exports_slotted`]); its last eight record the trie's length
/// when encoded whole, then the length in use.
pub const EXPORT_ROOT_SLOT: usize = 256;

/// [`encode_exports`] with the root in a slot of [`EXPORT_ROOT_SLOT`]
/// bytes, its child offsets padded to five bytes, and the trie's length in
/// the slot's last eight: a patch can then rewrite the nodes on its names'
/// paths after the trie and the root in place, leaving every other node
/// where it is. A root too large for the slot is written as usual.
pub fn encode_exports_slotted(par: &bald_par::Par, exports: Vec<Export<'_>>) -> Vec<u8> {
    if exports.is_empty() {
        return Vec::new();
    }
    encode_exports_in(par, exports, true)
}

fn encode_exports_in(par: &bald_par::Par, exports: Vec<Export<'_>>, slot: bool) -> Vec<u8> {
    // By name through an inline key of its first 32 bytes, which settles
    // most comparisons without touching the name; then by position, so of
    // repeated names the last still wins below. Names hold no NUL, so the
    // key's zero padding orders a prefix first, as the bytes do.
    let prefix_key = |name: &[u8]| {
        let mut key = [0u8; 32];
        let length = name.len().min(32);
        key[..length].copy_from_slice(&name[..length]);
        (
            u128::from_be_bytes(key[..16].try_into().expect("16 bytes")),
            u128::from_be_bytes(key[16..].try_into().expect("16 bytes")),
        )
    };
    let mut order: Vec<((u128, u128), usize)> =
        (par.iter(&exports).enumerate()).map(|(index, export)| (prefix_key(export.name), index)).collect();
    par.sort_unstable_by(&mut order, |a, b| {
        a.0.cmp(&b.0).then_with(|| exports[a.1].name.get(32..).cmp(&exports[b.1].name.get(32..))).then(a.1.cmp(&b.1))
    });
    let sorted: Vec<&Export<'_>> = order.iter().map(|&(_, index)| &exports[index]).collect();
    let (nodes, order) = build_trie(par, &sorted);
    // The root must be at zero. A slotted root takes the whole slot, its
    // child offsets five bytes each. Otherwise reserve up to five bytes per
    // child (a Mach-O export blob has a 32-bit size). Only the tail of the
    // root is padded: dyld still reads tightly packed, canonical ULEBs.
    let root = &nodes[0];
    let fixed = fixed_size(root.terminal, &root.edges);
    let slot = slot && fixed + 5 * root.edges.len() + 8 <= EXPORT_ROOT_SLOT;
    let root_end = if slot {
        EXPORT_ROOT_SLOT
    } else if nodes.len() == 2 {
        // A single leaf follows the root immediately.
        let width = uleb_size((fixed + 1) as u64);
        fixed + uleb_size((fixed + width) as u64)
    } else {
        fixed + root.edges.len() * 5
    };
    // Every other node follows its children (postorder), so the offsets it
    // holds are known when it is sized: one pass lays the trie out.
    let mut positions = vec![0; nodes.len()];
    let encoded_size = lay_out(&nodes, &order, &mut positions, root_end);
    let mut out = vec![0u8; encoded_size.next_multiple_of(8)];
    let (head, mut rest) = out[..encoded_size].split_at_mut(root_end);
    put_node(head, 0, nodes[0].terminal, &nodes[0].edges, &positions, slot);
    // Runs of nodes in layout order serialize independently and concatenate.
    const RUN: usize = 4096;
    let mut pieces = Vec::with_capacity(order.len().div_ceil(RUN));
    for run in order.chunks(RUN) {
        let next = order.get((pieces.len() + 1) * RUN);
        let end = next.map_or(encoded_size, |&i| positions[i]);
        let (piece, tail) = rest.split_at_mut(end - positions[run[0]]);
        pieces.push((run, piece));
        rest = tail;
    }
    par.into_iter(pieces).for_each(|(run, piece)| {
        let end = put_nodes(piece, &nodes, run, &positions);
        debug_assert_eq!(end, piece.len());
    });
    if slot {
        let length = u32::try_from(encoded_size).unwrap_or(u32::MAX);
        // Encoded whole, and in use: a splice appends at the second.
        out[EXPORT_ROOT_SLOT - 8..EXPORT_ROOT_SLOT - 4].copy_from_slice(&length.to_le_bytes());
        out[EXPORT_ROOT_SLOT - 4..EXPORT_ROOT_SLOT].copy_from_slice(&length.to_le_bytes());
    }
    out
}

/// The trie over sorted exports, from each name's common prefix with the
/// one before it. The stack holds the path to the previous name's node; a
/// new name climbs it to its shared depth, splitting an edge if that depth
/// falls inside one, then hangs its remainder there. No label is copied.
fn build_trie<'a>(par: &bald_par::Par, exports: &[&Export<'a>]) -> (Vec<Node<'a>>, Vec<usize>) {
    let shared: Vec<usize> = par
        .into_iter(0..exports.len())
        .map(|index| {
            index.checked_sub(1).map_or(0, |previous| common_prefix(exports[previous].name, exports[index].name))
        })
        .collect();
    let mut nodes = Vec::with_capacity(exports.len() * 2);
    nodes.push(Node::default());
    // Only non-root nodes are popped. An empty path denotes the root.
    let mut order = Vec::with_capacity(exports.len());
    let root = (0, 0);
    let mut path: Vec<(usize, usize)> = Vec::new();
    for (export, &common) in exports.iter().zip(&shared) {
        let name = export.name;
        while let Some(&(child, depth)) = path.last() {
            if depth <= common {
                break;
            }
            path.pop();
            // The sorted stream has finished this subtree. Splitting its
            // incoming edge still leaves the child itself complete.
            order.push(child);
            let (parent, parent_depth) = path.last().copied().unwrap_or(root);
            if parent_depth < common {
                // The shared depth falls inside the edge we just ascended.
                let middle = nodes.len();
                let edge = nodes[parent].edges.last_mut().expect("the edge to split");
                let (prefix, suffix) = edge.0.split_at(common - parent_depth);
                *edge = (prefix, middle);
                nodes.push(Node { edges: vec![(suffix, child)], ..Node::default() });
                path.push((middle, common));
                break;
            }
        }
        let (node, depth) = path.last().copied().unwrap_or(root);
        let node = if name.len() == depth {
            node
        } else {
            let leaf = nodes.len();
            nodes.push(Node::default());
            nodes[node].edges.push((&name[depth..], leaf));
            path.push((leaf, name.len()));
            leaf
        };
        let flags = export_flags(export.kind as u64, export.weak, export.reexport.is_some());
        nodes[node].terminal = Some(Terminal { flags, value: export.addr, reexport: export.reexport });
    }
    order.extend(path.into_iter().rev().map(|(node, _)| node));
    (nodes, order)
}

/// The length of `a` and `b`'s common prefix, eight bytes at a time: Rust
/// names share hundreds of bytes with their neighbours.
fn common_prefix(a: &[u8], b: &[u8]) -> usize {
    let length = a.len().min(b.len());
    let mut at = 0;
    while at + 8 <= length {
        let x = u64::from_le_bytes(a[at..at + 8].try_into().expect("8 bytes"));
        let y = u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"));
        if x != y {
            return at + ((x ^ y).trailing_zeros() / 8) as usize;
        }
        at += 8;
    }
    at + (a[at..length].iter()).zip(&b[at..length]).take_while(|(x, y)| x == y).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uleb_roundtrip() {
        for v in [0u64, 1, 127, 128, 255, 16384, 0x1_0000_0000] {
            let mut b = Vec::new();
            uleb(&mut b, v);
            let mut got = 0u64;
            let mut shift = 0;
            for &byte in &b {
                got |= ((byte & 0x7f) as u64) << shift;
                shift += 7;
                if byte & 0x80 == 0 {
                    break;
                }
            }
            assert_eq!(got, v);
        }
    }

    #[test]
    fn export_trie_nonempty_and_padded() {
        let blob = bald_test_support_par::par(|par| {
            encode_exports(
                par,
                vec![
                    Export {
                        name: b"_foo",
                        addr: 0x1000,
                        weak: false,
                        kind: crate::ExportKind::Regular,
                        reexport: None,
                    },
                    Export {
                        name: b"_foobar",
                        addr: 0x2000,
                        weak: false,
                        kind: crate::ExportKind::Regular,
                        reexport: None,
                    },
                    Export {
                        name: b"_baz",
                        addr: 0x3000,
                        weak: false,
                        kind: crate::ExportKind::Regular,
                        reexport: None,
                    },
                ],
            )
        });
        assert!(!blob.is_empty());
        assert_eq!(blob.len() % 8, 0);
    }

    fn decode_trie(blob: &[u8]) -> Vec<(Vec<u8>, u64, u64)> {
        fn read(blob: &[u8], pos: &mut usize) -> u64 {
            let (mut value, mut shift) = (0u64, 0);
            loop {
                let byte = blob[*pos];
                *pos += 1;
                value |= u64::from(byte & 0x7f) << shift;
                shift += 7;
                if byte & 0x80 == 0 {
                    return value;
                }
            }
        }
        fn walk(blob: &[u8], node: usize, prefix: &mut Vec<u8>, out: &mut Vec<(Vec<u8>, u64, u64)>) {
            let mut pos = node;
            let size = read(blob, &mut pos) as usize;
            let after = pos + size;
            if size > 0 {
                let flags = read(blob, &mut pos);
                let addr = read(blob, &mut pos);
                out.push((prefix.clone(), flags, addr));
            }
            pos = after;
            let children = blob[pos];
            pos += 1;
            for _ in 0..children {
                let len = blob[pos..].iter().position(|&b| b == 0).unwrap();
                let keep = prefix.len();
                prefix.extend_from_slice(&blob[pos..pos + len]);
                pos += len + 1;
                let child = read(blob, &mut pos) as usize;
                walk(blob, child, prefix, out);
                prefix.truncate(keep);
            }
        }
        let mut out = Vec::new();
        walk(blob, 0, &mut Vec::new(), &mut out);
        out
    }

    #[test]
    fn common_prefix_matches_a_bytewise_scan() {
        let names: &[&[u8]] =
            &[b"", b"a", b"abcdefgh", b"abcdefghi", b"abcdefgX", b"abcdefghijklmnopq", b"abcdefghijklmnoZ"];
        for a in names {
            for b in names {
                let slow = a.iter().zip(*b).take_while(|(x, y)| x == y).count();
                assert_eq!(common_prefix(a, b), slow, "{a:?} {b:?}");
            }
        }
    }

    #[test]
    fn postorder_crosses_serialization_runs_and_uleb_boundaries() {
        let names: Vec<_> = (0..9800).map(|i| format!("{}prefix_{i:05}", if i % 2 == 0 { "a" } else { "z" })).collect();
        for slotted in [false, true] {
            let exports = names
                .iter()
                .enumerate()
                .rev()
                .map(|(i, name)| Export {
                    name: name.as_bytes(),
                    addr: i as u64,
                    weak: false,
                    kind: ExportKind::Regular,
                    reexport: None,
                })
                .collect();
            let blob = bald_test_support_par::par(|par| {
                if slotted { encode_exports_slotted(par, exports) } else { encode_exports(par, exports) }
            });
            let decoded = decode_trie(&blob);
            assert_eq!(decoded.len(), names.len());
            for (name, _, addr) in decoded {
                assert_eq!(name, names[addr as usize].as_bytes());
            }
        }
    }

    /// Every name decodes to its own flags and address, including names that
    /// are prefixes of others and a repeated name, whose last entry wins.
    #[test]
    fn export_trie_round_trips() {
        let names: &[&[u8]] = &[b"_a", b"_ab", b"_abc", b"_abd", b"_b", b"_ba", b"__mh_execute_header", b"_", b"_ab"];
        let exports = names
            .iter()
            .enumerate()
            .map(|(index, name)| Export {
                name,
                addr: 0x100 * index as u64 + 0x4000,
                weak: index % 3 == 0,
                kind: crate::ExportKind::Regular,
                reexport: None,
            })
            .collect();
        let mut decoded = decode_trie(&bald_test_support_par::par(|par| encode_exports(par, exports)));
        decoded.sort();
        let mut expected: Vec<(Vec<u8>, u64, u64)> = names
            .iter()
            .enumerate()
            .filter(|&(index, name)| !names[index + 1..].contains(name))
            .map(|(index, name)| {
                let flags = if index % 3 == 0 {
                    bald_macho_types::EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION
                } else {
                    EXPORT_SYMBOL_FLAGS_KIND_REGULAR
                };
                (name.to_vec(), flags, 0x100 * index as u64 + 0x4000)
            })
            .collect();
        expected.sort();
        assert_eq!(decoded, expected);
    }
}

/// Image-relative LC_FUNCTION_STARTS value, including the Thumb bit.
/// A previous image already encoded that bit in its deltas.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
#[repr(transparent)]
pub struct FunctionStart(u64);
impl FunctionStart {
    #[inline]
    pub fn for_symbol(cpu: i32, symbol: &bald_macho_types::Nlist64, offset: u64) -> Self {
        let thumb = cpu == bald_macho_types::CPU_TYPE_ARM && symbol.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0;
        Self(offset | u64::from(thumb))
    }
    #[inline]
    pub fn next(self, delta: u64) -> Self {
        Self(self.0 + delta)
    }
}

/// `LC_FUNCTION_STARTS`: ULEB128 deltas between function addresses.
///
/// Each value is the distance from the previous function start, the first
/// being the distance from the image base; a zero terminates the list and the
/// blob is padded. Crash reporters and debuggers use it to attribute an
/// address to a function in a STRIPPED image, where the symbol table is gone.
///
/// `addrs` are image-relative offsets; they are sorted and deduplicated here,
/// so callers may pass them in any order.
///
/// ```compile_fail,E0308
/// bald_macho_dyld::encode_function_starts(vec![0x460u64]);
/// ```
pub fn encode_function_starts(mut addrs: Vec<FunctionStart>) -> Vec<u8> {
    addrs.sort();
    addrs.dedup();
    if addrs.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(addrs.len() + 8);
    let mut prev = 0u64;
    for FunctionStart(a) in addrs {
        // A delta of 0 would terminate the list, which is why duplicates are
        // removed above rather than encoded.
        uleb(&mut out, a - prev);
        prev = a;
    }
    terminate_starts(out)
}

/// Merge additions into the ascending starts of the previous image.
/// `removed` visits old absolute addresses in order. Only the additions
/// need to be sorted or held as expanded addresses.
pub fn patch_function_starts(
    old: &[u8],
    base: u64,
    mut added: Vec<FunctionStart>,
    mut removed: impl FnMut(u64) -> bool,
) -> Option<Vec<u8>> {
    added.sort_unstable();
    let mut added = added.into_iter().peekable();
    let mut out = Vec::with_capacity(old.len());
    let mut previous = 0;
    let mut emit = |address| {
        if address != previous || out.is_empty() {
            uleb(&mut out, address - previous);
            previous = address;
        }
    };
    let (mut at, mut address) = (0, 0u64);
    while at < old.len() {
        let delta = bald_binary_read::leb128::read_uleb128(old, &mut at).ok()?;
        if delta == 0 {
            break;
        }
        address = address.checked_add(delta)?;
        if removed(base.checked_add(address)?) {
            continue;
        }
        while let Some(next) = added.next_if(|next| next.0 <= address) {
            emit(next.0);
        }
        emit(address);
    }
    for next in added {
        emit(next.0);
    }
    Some(terminate_starts(out))
}

fn terminate_starts(mut out: Vec<u8>) -> Vec<u8> {
    if !out.is_empty() {
        out.push(0);
        while !out.len().is_multiple_of(8) {
            out.push(0);
        }
    }
    out
}

#[cfg(test)]
mod function_starts_tests {
    use super::{FunctionStart, encode_function_starts, patch_function_starts};

    #[test]
    fn thumb_starts_survive_a_patch() {
        use bald_macho_types::{CPU_TYPE_ARM, CPU_TYPE_ARM64, N_ARM_THUMB_DEF, Nlist64};
        let symbol = Nlist64 { n_strx: 0, n_type: 0, n_sect: 0, n_desc: N_ARM_THUMB_DEF, n_value: 0 };
        let thumb = FunctionStart::for_symbol(CPU_TYPE_ARM, &symbol, 0x100);
        let other = FunctionStart::for_symbol(CPU_TYPE_ARM64, &symbol, 0x100);
        let previous = FunctionStart::default().next(0x101);
        assert_eq!(decode(&encode_function_starts(vec![other, previous, thumb])), [0x100, 0x101]);
        let old = encode_function_starts(vec![previous]);
        let patched = patch_function_starts(&old, 0x1000, vec![other, thumb], |_| false).unwrap();
        assert_eq!(decode(&patched), [0x100, 0x101]);
    }

    #[test]
    fn patch_matches_reencoding_the_survivors_and_additions() {
        let base = 1u64 << 32;
        let old = [1, 128, 256, 16_639, 33_023, 1 << 40];
        let bytes = encode_function_starts(old.map(FunctionStart).to_vec());
        for mask in 0..1 << old.len() {
            let keep = |i| mask & (1usize << i) == 0;
            for added in [&[][..], &[256, 1, 127, 256, 1 << 41, 16_384, 2, 1 << 40][..]] {
                let added: Vec<_> = added.iter().copied().map(FunctionStart).collect();
                let mut expected = added.clone();
                let mut i = 0;
                let patched = patch_function_starts(&bytes, base, added, |address| {
                    assert_eq!(address, base + old[i]);
                    i += 1;
                    !keep(i - 1)
                });
                assert_eq!(i, old.len());
                for (i, start) in old.into_iter().enumerate() {
                    if keep(i) {
                        expected.push(FunctionStart(start));
                    }
                }
                assert_eq!(patched, Some(encode_function_starts(expected)));
            }
        }
    }

    #[test]
    fn patch_honors_the_terminator_and_checks_deltas() {
        let patch = |bytes: &[u8], base| patch_function_starts(bytes, base, Vec::new(), |_| false);
        assert_eq!(patch(&[0x81, 0, 0, 4], 0), Some(encode_function_starts(vec![FunctionStart(1)])));
        assert_eq!(patch(&[0x80], 0), None);
        assert_eq!(patch(&[0x80; 10], 0), None);
        let mut last = encode_function_starts(vec![FunctionStart(u64::MAX)]);
        assert_eq!(patch(&last, 0).unwrap(), last);
        assert_eq!(patch(&last, 1), None);
        last[10] = 1;
        assert_eq!(patch(&last, 0), None);
        let added = vec![FunctionStart(3), FunctionStart(2)];
        assert_eq!(patch_function_starts(&[], 0, added.clone(), |_| true), Some(encode_function_starts(added)));
    }

    fn decode(b: &[u8]) -> Vec<u64> {
        let (mut i, mut addr, mut out) = (0usize, 0u64, Vec::new());
        while i < b.len() {
            let (mut v, mut sh) = (0u64, 0u32);
            loop {
                let c = b[i];
                i += 1;
                v |= ((c & 0x7f) as u64) << sh;
                sh += 7;
                if c & 0x80 == 0 {
                    break;
                }
            }
            if v == 0 {
                break;
            }
            addr += v;
            out.push(addr);
        }
        out
    }

    /// The exact blob ld64 produced for a hello-world with one function at
    /// image offset 0x460: `e0 08 00` then padding to 8 bytes.
    #[test]
    fn matches_ld64_for_a_single_function() {
        let b = encode_function_starts(vec![FunctionStart(0x460)]);
        assert_eq!(b.len(), 8, "padded to 8");
        assert_eq!(&b[..3], &[0xe0, 0x08, 0x00]);
        assert_eq!(decode(&b), vec![0x460]);
    }

    /// Deltas, not absolutes — and unsorted or duplicated input must not
    /// produce a zero delta, which would silently truncate the list.
    #[test]
    fn sorts_dedups_and_round_trips() {
        let b = encode_function_starts([0x800, 0x100, 0x800, 0x4000, 0x100].map(FunctionStart).to_vec());
        assert_eq!(decode(&b), vec![0x100, 0x800, 0x4000]);
    }

    #[test]
    fn empty_input_emits_nothing() {
        assert!(encode_function_starts(Vec::new()).is_empty());
    }
}

#[test]
fn only_special_libraries_from_minus_15_fit_an_opcode() {
    let encode = |ordinal| {
        encode_bind(&[Bind {
            seg: bald_macho_ids::OutputSegmentId::from_usize_unchecked(1),
            seg_off: 8,
            dylib_ordinal: bald_macho_ids::DylibOrdinal::from_raw(ordinal),
            name: b"a".to_vec(),
            addend: 0,
            weak: false,
            auth: None,
        }])
    };
    assert_eq!(encode(-15).unwrap(), [0x51, 0x31, 0x40, b'a', 0, 0x71, 8, 0x90, 0, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(encode(0).unwrap()[1..3], [0x20, 0]);
    let error = format!("{:?}", encode(-16).unwrap_err());
    assert!(error.contains("ordinal -16 does not fit"), "{error}");
}
