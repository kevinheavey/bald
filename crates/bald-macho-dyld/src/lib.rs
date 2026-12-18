//! Encoders for the `LC_DYLD_INFO` metadata streams: ULEB/SLEB integers, the
//! rebase opcode program, the bind opcode program, and the export trie. dyld
//! interprets these at load time to slide internal pointers (rebase), resolve
//! imports (bind), and answer `dlsym`/two-level lookups (exports).

use bald_binary_write::{write_sleb128 as sleb, write_uleb128 as uleb};
use bald_macho_chain_encoding::{Auth, DiagnosticResult, unsupported};
use bald_macho_ids::{DylibOrdinal, OutputSegmentId};
use bald_macho_types::{
    BIND_OPCODE_DO_BIND, BIND_OPCODE_DONE, BIND_OPCODE_SET_ADDEND_SLEB, BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB,
    BIND_OPCODE_SET_DYLIB_SPECIAL_IMM, BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB,
    BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM, BIND_OPCODE_SET_TYPE_IMM, BIND_SYMBOL_FLAGS_NON_WEAK_DEFINITION,
    BIND_TYPE_POINTER, EXPORT_SYMBOL_FLAGS_KIND_ABSOLUTE, EXPORT_SYMBOL_FLAGS_KIND_REGULAR,
    EXPORT_SYMBOL_FLAGS_KIND_THREAD_LOCAL, EXPORT_SYMBOL_FLAGS_REEXPORT, EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION,
    REBASE_OPCODE_DO_REBASE_IMM_TIMES, REBASE_OPCODE_DO_REBASE_ULEB_TIMES, REBASE_OPCODE_DONE,
    REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB, REBASE_OPCODE_SET_TYPE_IMM, REBASE_TYPE_POINTER,
};
use rayon::prelude::*;

/// One pointer-sized location to rebase (slide by the load bias).
#[derive(Clone)]
pub struct Rebase {
    /// Output segment index (0-based, in load-command emission order).
    pub seg: OutputSegmentId,
    /// Offset of the pointer within that segment.
    pub seg_off: u64,
    /// arm64e: how dyld must sign the pointer it writes here.
    pub auth: Option<Auth>,
}

/// `opcode` naming segment `seg` in its 4-bit immediate, which reaches
/// only the first 16 segments.
#[inline]
fn with_segment<const OPCODE: u8>(seg: OutputSegmentId) -> Result<u8, u8> {
    let raw = seg.raw();
    if raw > 0x0f {
        return Err(raw);
    }
    Ok(OPCODE | raw)
}

#[cold]
fn invalid_segment<T>(raw: u8) -> DiagnosticResult<T> {
    Err(unsupported(format!(
        "a pointer in segment {raw} needs a rebase or bind, but the classic dyld \
         opcodes name only segments 0 to 15; target a release with chained fixups"
    )))
}

struct SortedRebases<'a> {
    first: &'a Rebase,
    tail: &'a [Rebase],
}
impl<'a> SortedRebases<'a> {
    fn new(rows: &'a mut [Rebase]) -> Option<Self> {
        rows.sort_by_key(|r| (r.seg, r.seg_off));
        let (first, tail) = rows.split_first()?;
        Some(Self { first, tail })
    }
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
    let Some(rows) = SortedRebases::new(&mut rebases) else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    encode_sorted_rebases(&mut out, rows, width).or_else(invalid_segment)?;
    while out.len() % 8 != 0 {
        out.push(0);
    }
    Ok(out)
}

#[inline(always)]
fn encode_sorted_rebases(out: &mut Vec<u8>, rebases: SortedRebases<'_>, width: PointerWidth) -> Result<(), u8> {
    let stride = width as u64;
    out.push(REBASE_OPCODE_SET_TYPE_IMM | REBASE_TYPE_POINTER);
    let first = rebases.first;
    let mut segment_opcode = with_segment::<REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB>(first.seg)?;
    out.push(segment_opcode);
    uleb(out, first.seg_off);
    let mut cur_seg = first.seg;
    let mut cur_off = first.seg_off + stride;
    let mut pending = 1u64;
    for r in rebases.tail {
        if r.seg != cur_seg || r.seg_off != cur_off {
            if r.seg != cur_seg {
                segment_opcode = with_segment::<REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB>(r.seg)?;
                cur_seg = r.seg;
            }
            if pending <= 15 {
                // One append for the run and the next location's opcode.
                out.extend_from_slice(&[REBASE_OPCODE_DO_REBASE_IMM_TIMES | pending as u8, segment_opcode]);
            } else {
                rebase_run(out, pending);
                out.push(segment_opcode);
            }
            uleb(out, r.seg_off);
            cur_off = r.seg_off;
            pending = 0;
        }
        pending += 1;
        cur_off += stride;
    }
    rebase_run(out, pending);
    out.push(REBASE_OPCODE_DONE);
    Ok(())
}

#[inline]
fn rebase_run(out: &mut Vec<u8>, count: u64) {
    let opcode =
        if count <= 15 { REBASE_OPCODE_DO_REBASE_IMM_TIMES | count as u8 } else { REBASE_OPCODE_DO_REBASE_ULEB_TIMES };
    out.push(opcode);
    if count > 15 {
        uleb(out, count);
    }
}

/// One imported symbol to bind at a pointer location.
#[derive(Clone)]
pub struct Bind {
    pub seg: OutputSegmentId,
    pub seg_off: u64,
    pub dylib_ordinal: DylibOrdinal,
    pub name: Vec<u8>,
    pub addend: i64,
    pub weak: bool,
    /// arm64e: how dyld must sign the bound pointer.
    pub auth: Option<Auth>,
}

enum ClassicOrdinal {
    Regular(u64),
    Special(u8),
}
impl ClassicOrdinal {
    fn new(ordinal: DylibOrdinal) -> DiagnosticResult<Self> {
        match ordinal.raw() {
            n @ 0.. => Ok(Self::Regular(n as u64)),
            n @ -15..=-1 => Ok(Self::Special(n.to_le_bytes()[0] & 15)),
            n => Err(unsupported(format!("classic bind ordinal {n} does not fit a special immediate"))),
        }
    }
}
/// Encode a bind opcode stream (non-lazy binds; one DO_BIND per location).
pub fn encode_bind(binds: &[Bind]) -> DiagnosticResult<Vec<u8>> {
    let mut out = Vec::new();
    if binds.is_empty() {
        return Ok(out);
    }
    out.push(BIND_OPCODE_SET_TYPE_IMM | BIND_TYPE_POINTER);
    let mut cur_ord = None;
    let mut cur_addend = 0i64;
    for b in binds {
        if Some(b.dylib_ordinal) != cur_ord {
            match ClassicOrdinal::new(b.dylib_ordinal)? {
                ClassicOrdinal::Regular(n) => {
                    out.push(BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB);
                    uleb(&mut out, n);
                }
                ClassicOrdinal::Special(imm) => out.push(BIND_OPCODE_SET_DYLIB_SPECIAL_IMM | imm),
            }
            cur_ord = Some(b.dylib_ordinal);
        }
        let flags = if b.weak { 0x01 } else { 0x00 };
        out.push(BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM | flags);
        out.extend_from_slice(&b.name);
        out.push(0);
        if b.addend != cur_addend {
            out.push(BIND_OPCODE_SET_ADDEND_SLEB);
            sleb(&mut out, b.addend);
            cur_addend = b.addend;
        }
        out.push(with_segment::<BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB>(b.seg).or_else(invalid_segment)?);
        uleb(&mut out, b.seg_off);
        out.push(BIND_OPCODE_DO_BIND);
    }
    out.push(BIND_OPCODE_DONE);
    while out.len() % 8 != 0 {
        out.push(0);
    }
    Ok(out)
}

/// One location holding a pointer to a weak definition that dyld must
/// re-resolve to the definition every loaded image agrees on (coalescing).
pub struct WeakBind {
    pub seg: OutputSegmentId,
    pub seg_off: u64,
    pub name: Vec<u8>,
    pub addend: i64,
    /// Chained arm64e weak lookups must retain the pointer's signing scheme.
    pub auth: Option<Auth>,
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
    encode_sorted_weak(&mut out, &binds, strong.into_iter()).or_else(invalid_segment)?;
    while out.len() % 8 != 0 {
        out.push(0);
    }
    Ok(out)
}

#[inline(always)]
fn encode_sorted_weak<'a>(
    out: &mut Vec<u8>,
    binds: &[WeakBind],
    strong: impl Iterator<Item = &'a [u8]>,
) -> Result<(), u8> {
    let mut strong = strong.peekable();
    if !binds.is_empty() {
        out.push(BIND_OPCODE_SET_TYPE_IMM | BIND_TYPE_POINTER);
    }
    let mut current: Option<&[u8]> = None;
    let mut addend = 0i64;
    for bind in binds {
        while strong.peek().is_some_and(|name| *name < bind.name.as_slice()) {
            write_weak_symbol(out, strong.next().unwrap(), true);
        }
        if current != Some(bind.name.as_slice()) {
            let non_weak = strong.peek().is_some_and(|name| *name == bind.name.as_slice());
            if non_weak {
                strong.next();
            }
            write_weak_symbol(out, &bind.name, non_weak);
            current = Some(bind.name.as_slice());
        }
        if bind.addend != addend {
            out.push(BIND_OPCODE_SET_ADDEND_SLEB);
            sleb(out, bind.addend);
            addend = bind.addend;
        }
        out.push(with_segment::<BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB>(bind.seg)?);
        uleb(out, bind.seg_off);
        out.push(BIND_OPCODE_DO_BIND);
    }
    for name in strong {
        write_weak_symbol(out, name, true);
    }
    out.push(BIND_OPCODE_DONE);
    Ok(())
}

fn write_weak_symbol(out: &mut Vec<u8>, name: &[u8], non_weak: bool) {
    out.push(
        BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM | if non_weak { BIND_SYMBOL_FLAGS_NON_WEAK_DEFINITION } else { 0 },
    );
    out.extend_from_slice(name);
    out.push(0);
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

struct TrieNode<'a> {
    /// Terminal payload if a full export name ends at this node.
    terminal: Option<(u64, u64, &'a [u8])>, // (flags, addr)
    edges: Vec<(&'a [u8], usize)>, // (substring, child index)
    /// Byte offset of this node in the serialized blob (filled during layout).
    offset: usize,
}

pub fn encode_exports_reusing(
    par: &bald_par::Par,
    exports: Vec<Export<'_>>,
    reuse: Option<&bald_relink_reuse::Session>,
    slotted: bool,
) -> Vec<u8> {
    let encode = |par, exports| if slotted { encode_exports_slotted(par, exports) } else { encode_exports(par, exports) };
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
    let (mut nodes, order) = build_trie(par, &sorted);
    // The root must be at zero. A slotted root takes the whole slot, its
    // child offsets five bytes each. Otherwise reserve up to five bytes per
    // child (a Mach-O export blob has a 32-bit size). Only the tail of the
    // root is padded: dyld still reads tightly packed, canonical ULEBs.
    let root = &nodes[0];
    let fixed = fixed_node_size(root);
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
    let mut encoded_size = root_end;
    for &i in &order {
        nodes[i].offset = encoded_size;
        encoded_size += node_size(&nodes, i, fixed_node_size(&nodes[i]));
    }
    let mut out = vec![0u8; encoded_size.next_multiple_of(8)];
    let (head, mut rest) = out[..encoded_size].split_at_mut(root_end);
    serialize_node(&nodes, 0, head, &mut 0, slot);
    // Runs of nodes in layout order serialize independently and concatenate.
    const RUN: usize = 4096;
    let mut pieces = Vec::with_capacity(order.len().div_ceil(RUN));
    for run in order.chunks(RUN) {
        let next = order.get((pieces.len() + 1) * RUN);
        let end = next.map_or(encoded_size, |&i| nodes[i].offset);
        let (piece, tail) = rest.split_at_mut(end - nodes[run[0]].offset);
        pieces.push((run, piece));
        rest = tail;
    }
    par.into_iter(pieces).for_each(|(run, piece)| {
        let mut at = 0;
        for &i in run {
            serialize_node(&nodes, i, piece, &mut at, false);
        }
        debug_assert_eq!(at, piece.len());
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
fn build_trie<'a>(par: &bald_par::Par, exports: &[&Export<'a>]) -> (Vec<TrieNode<'a>>, Vec<usize>) {
    let shared: Vec<usize> = par
        .into_iter(0..exports.len())
        .map(|index| {
            index.checked_sub(1).map_or(0, |previous| common_prefix(exports[previous].name, exports[index].name))
        })
        .collect();
    let empty = || TrieNode { terminal: None, edges: Vec::new(), offset: 0 };
    let mut nodes = Vec::with_capacity(exports.len() * 2);
    nodes.push(empty());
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
                nodes.push(TrieNode { terminal: None, edges: vec![(suffix, child)], offset: 0 });
                path.push((middle, common));
                break;
            }
        }
        let (node, depth) = path.last().copied().unwrap_or(root);
        let node = if name.len() == depth {
            node
        } else {
            let leaf = nodes.len();
            nodes.push(empty());
            nodes[node].edges.push((&name[depth..], leaf));
            path.push((leaf, name.len()));
            leaf
        };
        let kind = export.kind as u64;
        let flags = if export.weak { kind | EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION } else { kind }
            | if export.reexport.is_some() { EXPORT_SYMBOL_FLAGS_REEXPORT } else { 0 };
        nodes[node].terminal = Some((flags, export.addr, export.reexport.unwrap_or_default()));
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

// Layout needs only ULEB widths; do not allocate an encoded buffer per field.
fn uleb_size(value: u64) -> usize {
    ((64 - value.leading_zeros()).max(1) as usize).div_ceil(7)
}

/// A re-export's terminal ends with the name it imports, empty for the
/// same name: just the terminating NUL.
fn terminal_size(terminal: Option<(u64, u64, &[u8])>) -> usize {
    terminal.map_or(0, |(flags, addr, import_name)| {
        uleb_size(flags)
            + uleb_size(addr)
            + if flags & EXPORT_SYMBOL_FLAGS_REEXPORT != 0 { import_name.len() + 1 } else { 0 }
    })
}

fn fixed_node_size(n: &TrieNode<'_>) -> usize {
    let term = terminal_size(n.terminal);
    uleb_size(term as u64) + term + 1 + n.edges.iter().map(|(edge, _)| edge.len() + 1).sum::<usize>()
}

fn node_size(nodes: &[TrieNode], i: usize, fixed: usize) -> usize {
    fixed + nodes[i].edges.iter().map(|(_, child)| uleb_size(nodes[*child].offset as u64)).sum::<usize>()
}

/// Write node `i` at `out[*at..]`, which the layout sized for it exactly;
/// a slotted root's child offsets take five bytes each, and its slot's
/// rest stays as it is (zeros).
fn serialize_node(nodes: &[TrieNode], i: usize, out: &mut [u8], at: &mut usize, slotted: bool) {
    let start = *at;
    fn put_uleb(out: &mut [u8], at: &mut usize, mut value: u64) {
        loop {
            let byte = (value & 0x7f) as u8;
            value >>= 7;
            if value == 0 {
                out[*at] = byte;
                *at += 1;
                return;
            }
            out[*at] = byte | 0x80;
            *at += 1;
        }
    }
    let n = &nodes[i];
    put_uleb(out, at, terminal_size(n.terminal) as u64);
    if let Some((flags, addr, import_name)) = n.terminal {
        put_uleb(out, at, flags);
        put_uleb(out, at, addr);
        if flags & EXPORT_SYMBOL_FLAGS_REEXPORT != 0 {
            out[*at..*at + import_name.len()].copy_from_slice(import_name);
            *at += import_name.len();
            out[*at] = 0;
            *at += 1;
        }
    }
    out[*at] = n.edges.len() as u8;
    *at += 1;
    for (edge, child) in &n.edges {
        out[*at..*at + edge.len()].copy_from_slice(edge);
        *at += edge.len() + 1;
        if slotted {
            let offset = nodes[*child].offset as u64;
            for shift in 0..4 {
                out[*at] = ((offset >> (7 * shift)) & 0x7f) as u8 | 0x80;
                *at += 1;
            }
            out[*at] = (offset >> 28) as u8;
            *at += 1;
        } else {
            put_uleb(out, at, nodes[*child].offset as u64);
        }
    }
    if slotted {
        *at = start + EXPORT_ROOT_SLOT;
    }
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
                let flags =
                    if index % 3 == 0 { EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION } else { EXPORT_SYMBOL_FLAGS_KIND_REGULAR };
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
    #[inline]
    pub fn offset(self) -> u64 {
        self.0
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
    // A patch passes the image's sorted starts and then its new ones: the
    // stable sort merges such runs in linear time.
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
    out.push(0);
    while out.len() % 8 != 0 {
        out.push(0);
    }
    out
}

#[cfg(test)]
mod function_starts_tests {
    use super::{FunctionStart, encode_function_starts};

    #[test]
    fn thumb_starts_survive_a_patch() {
        use bald_macho_types::{CPU_TYPE_ARM, CPU_TYPE_ARM64, N_ARM_THUMB_DEF, Nlist64};
        let symbol = Nlist64 { n_strx: 0, n_type: 0, n_sect: 0, n_desc: N_ARM_THUMB_DEF, n_value: 0 };
        let thumb = FunctionStart::for_symbol(CPU_TYPE_ARM, &symbol, 0x100);
        let other = FunctionStart::for_symbol(CPU_TYPE_ARM64, &symbol, 0x100);
        let previous = FunctionStart::default().next(0x101);
        assert_eq!(decode(&encode_function_starts(vec![other, previous, thumb])), [0x100, 0x101]);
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

#[cfg(kani)]
mod proofs;

#[test]
fn special_ordinal_must_round_trip() {
    assert!(matches!(ClassicOrdinal::new(DylibOrdinal::from_raw(-15)), Ok(ClassicOrdinal::Special(1))));
    assert!(ClassicOrdinal::new(DylibOrdinal::from_raw(-16)).is_err());
    assert!(matches!(ClassicOrdinal::new(DylibOrdinal::SELF), Ok(ClassicOrdinal::Regular(0))));
}
