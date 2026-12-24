use bald_binary_read::endian::{ByteOrder, Le};
pub mod long_table;
pub mod sketch;

use core::mem::size_of;
use std::hash::Hasher;
use std::num::NonZeroU32;

use hashbrown::HashTable;
use rustc_hash::FxHasher;

use bald_arithmetic::align_up_pow2 as align_up;
use bald_global_name::ShortBytes;
use bald_layout_merge_types::{MergeFrag, MergeWrite};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed};

/// Dedup shard counts. Fragments partition by content, so the merge layout
/// that falls out is deterministic. With about twelve workers, sixteen shards
/// beat eight because hot names skew shards.
pub const SMALL_MERGE_SHARDS: usize = 16;
pub const SMALL_MERGE_OFFSETS: usize = SMALL_MERGE_SHARDS + 1;
/// Large debug links: sixteen shards on twelve workers leave an imbalanced
/// 12+4 wave; 32 make the last wave half-sized. Smaller links avoid the
/// extra scan setup.
pub const LARGE_MERGE_SHARDS: usize = 32;
pub const LARGE_MERGE_OFFSETS: usize = LARGE_MERGE_SHARDS + 1;

/// Index of one input section within an SHF_MERGE pass. The non-zero
/// encoding keeps `Option<MergeInputId>` compact for the per-file section
/// lookup used by merge GC.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MergeInputId(NonZeroU32);

impl MergeInputId {
    /// Construct a single ID. Panics if the one-based encoding would overflow.
    #[inline(always)]
    pub const fn from_usize_unchecked(index: usize) -> Self {
        assert!(index < u32::MAX as usize, "merge input index out of range");
        Self(NonZeroU32::new(index as u32 + 1).unwrap())
    }

    /// IDs in input order. Check the count up front so the inner loop can
    /// encode each index without a separate overflow check.
    #[inline]
    pub fn range(count: usize) -> impl Iterator<Item = Self> {
        assert!(count <= u32::MAX as usize, "too many merge inputs");
        // The exclusive end can be 2^32, even on a 32-bit host.
        let end = count as u64 + 1;
        (1..end).map(|id| Self(NonZeroU32::new(id as u32).unwrap()))
    }

    #[inline(always)]
    pub const fn index(self) -> usize {
        (self.0.get() - 1) as usize
    }
}

const _: [(); 4] = [(); size_of::<MergeInputId>()];
const _: [(); 4] = [(); size_of::<Option<MergeInputId>>()];

#[test]
fn merge_input_id_boundaries() {
    assert_eq!(MergeInputId::range(0).count(), 0);
    let mut ids = MergeInputId::range(u32::MAX as usize);
    assert_eq!(ids.next().unwrap().index(), 0);
    assert_eq!(ids.nth(u32::MAX as usize - 2).unwrap().index(), u32::MAX as usize - 1);
    assert_eq!(ids.next(), None);
}

#[test]
#[should_panic(expected = "merge input index out of range")]
fn merge_input_id_rejects_zero_encoding() {
    MergeInputId::from_usize_unchecked(u32::MAX as usize);
}

#[cfg(target_pointer_width = "64")]
#[test]
#[should_panic(expected = "too many merge inputs")]
fn merge_input_range_rejects_oversized_count() {
    let _ = MergeInputId::range(u32::MAX as usize + 1);
}

/// Middle hash bits: the low bits select hashbrown's initial bucket and its
/// SIMD tag uses the top seven, so an independent selector preserves both
/// sources of entropy inside each shard.
#[inline]
pub fn shard_of<const SHARDS: usize>(h: u64) -> usize {
    (h >> 32) as usize & (SHARDS - 1)
}

/// One scanned fragment: two independent hashes, its length and where it
/// starts in the section. The giant-link dedup treats equal hashes and lengths
/// as equal bytes, so it never reads either copy of a duplicate.
///
/// A large debug link keeps a hundred million of these, and filling fresh
/// memory costs more than hashing the strings. So the length sits in the low
/// bits of the second hash, which leaves 117 bits of hash, and a fragment too
/// long for them is listed with its section ([`ScanSec::long`]).
#[repr(C, packed)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FragScan {
    pub h: u64,
    id: u64,
    pub in_off: u32,
}

const _: [(); 20] = [(); size_of::<FragScan>()];

impl FragScan {
    #[inline(always)]
    pub fn new(h: u64, h2: u64, in_off: u32, len: u32) -> Self {
        Self { h, id: Self::identity(h2, len), in_off }
    }

    /// The second hash with the fragment's length, up to `ORDER_LONG`, in
    /// its low bits.
    #[inline(always)]
    pub fn identity(h2: u64, len: u32) -> u64 {
        h2 & !u64::from(ORDER_LONG) | u64::from(len.min(u32::from(ORDER_LONG)))
    }

    #[inline(always)]
    pub fn id(&self) -> u64 {
        self.id
    }

    /// The fragment's length. `long` lists its section's long fragments.
    #[inline(always)]
    pub fn len(&self, long: &[LongFrag]) -> u32 {
        let short = self.id as u32 & u32::from(ORDER_LONG);
        if short == u32::from(ORDER_LONG) { LongFrag::at(long, self.in_off) } else { short }
    }

    /// `len`, or `ORDER_LONG` for every long fragment.
    #[inline(always)]
    pub fn short_len(&self) -> u32 {
        self.id as u32 & u32::from(ORDER_LONG)
    }
}

/// A fragment of `ORDER_LONG` bytes or more.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq, bytemuck::Pod, bytemuck::Zeroable)]
pub struct LongFrag {
    pub in_off: u32,
    pub len: u32,
}

impl LongFrag {
    #[cold]
    fn at(long: &[LongFrag], in_off: u32) -> u32 {
        let at = long.binary_search_by_key(&in_off, |long| long.in_off).expect("a long merge fragment is not listed");
        long[at].len
    }
}

/// Scan-order staging record. The slice index is the fragment index and the
/// input offset is the prefix sum of `len`, so neither needs to be stored.
#[repr(C, packed)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FragStage {
    pub h: u64,
    pub h2: u64,
    pub len: u32,
}

const _: [(); 20] = [(); size_of::<FragStage>()];

// The second fragment hash: the same two-lane folded-multiply structure as
// the scan's rustc-hash copy (so the NUL scan can compute both in one pass),
// with independent seeds and a different pairing of each block's words.
pub const HASH2_SEED1: u64 = 0x4528_21e6_38d0_1377;
pub const HASH2_SEED2: u64 = 0xbe54_66cf_34e9_0c6c;
const HASH2_BLOCK: u64 = 0xc0ac_29b7_c97c_50dd;
const HASH2_WORD: u64 = 0x3f84_d5b5_b547_0917;
const HASH2_FINAL: u64 = 0x9216_d5d9_8979_fb1b;

/// XOR the two halves of the full product. The callers supply their own seeds and mixing.
#[inline(always)]
pub fn fold_mul(x: u64, y: u64) -> u64 {
    let full = (x as u128).wrapping_mul(y as u128);
    (full as u64) ^ (full >> 64) as u64
}

/// Absorb one full 16-byte block `(x, y)` into lane state `u`.
#[inline(always)]
pub fn hash2_block(u: u64, x: u64, y: u64) -> u64 {
    fold_mul(u ^ y.rotate_left(29) ^ HASH2_BLOCK, x ^ HASH2_WORD)
}

/// Both fragment hashes finish with the same two words. Short inputs
/// sample overlapping ends. Long inputs use their final 16 bytes, which
/// may overlap the last bulk block.
#[inline(always)]
pub fn merge_hash_tail(data: &[u8]) -> (u64, u64) {
    let len = data.len();
    if let Some(tail) = data.last_chunk::<16>() {
        (Le::get_at::<u64>(tail, 0), Le::get_at::<u64>(tail, 8))
    } else if len >= 8 {
        (u64::from_le_bytes(*data.first_chunk().unwrap()), u64::from_le_bytes(*data.last_chunk().unwrap()))
    } else if len >= 4 {
        (
            u64::from(u32::from_le_bytes(*data.first_chunk().unwrap())),
            u64::from(u32::from_le_bytes(*data.last_chunk().unwrap())),
        )
    } else if len > 0 {
        (data[0] as u64, ((data[len - 1] as u64) << 8) | data[len / 2] as u64)
    } else {
        (0, 0)
    }
}

/// Finish the second hash of `data[..len]` after its full blocks (all but
/// the last 1..=16 bytes) went through `hash2_block`, alternating lanes.
#[inline(always)]
pub fn hash2_finish(data: &[u8], len: usize, mut u0: u64, mut u1: u64) -> u64 {
    let (x, y) = merge_hash_tail(&data[..len]);
    if len <= 16 {
        u0 = HASH2_SEED1;
        u1 = HASH2_SEED2;
    }
    fold_mul(fold_mul(u0 ^ x ^ HASH2_BLOCK, u1 ^ y ^ HASH2_WORD) ^ len as u64, HASH2_FINAL)
}

/// The first fragment hash of arbitrary bytes.
#[inline]
pub fn merge_hash(data: &[u8]) -> u64 {
    let mut h = FxHasher::default();
    h.write(data);
    h.finish()
}

/// The second fragment hash of arbitrary bytes.
pub fn merge_hash2(data: &[u8]) -> u64 {
    let (mut u0, mut u1) = (HASH2_SEED1, HASH2_SEED2);
    let mut pos = 0;
    while data.len() - pos > 16 {
        let x = Le::get_at::<u64>(data, pos);
        let y = Le::get_at::<u64>(data, pos + 8);
        let t = hash2_block(u0, x, y);
        u0 = u1;
        u1 = t;
        pos += 16;
    }
    hash2_finish(data, data.len(), u0, u1)
}

#[test]
fn second_hash_matches_cached_values_at_tail_boundaries() {
    let bytes: Vec<u8> = (1..=33).collect();
    for (len, expected) in [
        (0, 0x0440389692e1eeaf),
        (1, 0x6581ca6ed5222d7a),
        (2, 0x094150f141c08560),
        (3, 0x672dcf7f1b603d93),
        (4, 0x90fe59af010cc184),
        (7, 0x7ed452ea8e5add57),
        (8, 0xbe8a6c5b18b25993),
        (15, 0xaabc6048218be8ca),
        (16, 0xa2eb2264c7d9de3b),
        (17, 0x2c2bba98ef63fffc),
        (32, 0x53d57f0cda6f41b7),
        (33, 0xa110fa620f2b85d9),
    ] {
        assert_eq!(merge_hash2(&bytes[..len]), expected, "length {len}");
    }
}

/// A dedup table can only compare fragments while their inputs remain
/// borrowed. Exact bytes confirm the rare hash tag collision.
///
/// ```compile_fail,E0597
/// use bald_layout_bin_merge_core::{DedupEntry, dedup_fragment_slice};
/// fn insert<'link>(table: &mut hashbrown::HashTable<DedupEntry<'link>>) {
///     let data = [1u8];
///     dedup_fragment_slice::<false>((&[], &[]), &data, table, &[], 1, &mut 0, None);
/// }
/// ```
#[repr(C)]
pub struct DedupEntry<'link> {
    frag: ShortBytes<'link>,
    out: u32,
}

const _: [(); 16] = [(); size_of::<DedupEntry<'static>>()];

impl<'link> DedupEntry<'link> {
    #[inline]
    fn new(bytes: &'link [u8], out: u32) -> Self {
        Self { frag: ShortBytes::new(bytes), out }
    }

    #[inline]
    fn bytes(&self) -> &[u8] {
        self.frag.get()
    }

    /// Equal bytes are interchangeable only when the existing placement
    /// satisfies the input section's alignment. The shard base is aligned to
    /// the output section's maximum alignment, so the shard-local test is exact.
    #[inline(always)]
    fn serves(&self, frag: &[u8], mask: u64) -> bool {
        self.frag.len() as usize == frag.len() && u64::from(self.out) & mask == 0 && self.bytes() == frag
    }
}

/// Hashbrown asks for an entry hasher only when a table outgrows its fragment
/// census estimate. Keeping that recovery path outlined prevents it from
/// inflating the usual no-growth dedup loop.
#[cold]
#[inline(never)]
fn rehash_dedup_entry(e: &DedupEntry<'_>) -> u64 {
    merge_hash(e.bytes())
}

/// Set in a dedup result when the fragment owns its output bytes; the other
/// bits hold its shard-local output offset.
pub const DEDUP_OWNED: u32 = 1 << 31;

/// An exact comparison keeps all 32 offset bits. The compact table below
/// instead reserves the high bit of a 32-bit word for ownership. Shards
/// publish disjoint scan-order runs and join before any results are read.
#[derive(Default, bytemuck::Zeroable)]
pub struct ExactResult(AtomicU64);

impl ExactResult {
    #[inline]
    fn set(&self, out: u32, owned: bool) {
        self.0.store(u64::from(out) | (u64::from(owned) << 32), Relaxed);
    }

    #[inline]
    pub fn fragment(&self, (in_off, len): (u32, u32), shard: u8) -> MergeFrag {
        let word = self.0.load(Relaxed);
        MergeFrag { in_off, out_off: word as u32, len, owned: word >> 32 != 0, shard }
    }
}

/// Whether the shards can count: no table grows past `usize`, and no shard's end
/// passes 2^63, even if no fragment is a duplicate and each needs a full `align`.
/// The shards check their ends only once all fragments are placed.
pub fn countable(fragments: usize, bytes: u64, align: u64) -> bool {
    match (fragments as u64).checked_mul(align) {
        Some(gaps) => fragments < usize::MAX / 8 && gaps < 1 << 62 && bytes < 1 << 62,
        None => false,
    }
}

#[test]
fn merged_sections_whose_ends_could_wrap_are_refused() {
    assert!(countable(0, 0, 1) && countable(1 << 40, 1 << 50, 1 << 20));
    assert!(!countable(1 << 31, 1 << 31, 1 << 31), "2^62 bytes of padding");
    assert!(!countable(1 << 33, 1 << 33, 1 << 31), "the padding wraps");
    assert!(!countable(usize::MAX / 8, 1, 0) && !countable(1, 1 << 62, 1));
}

/// The result word of a fragment. A shard above 2 GiB gives wrong words here:
/// `dedup_frags` refuses it once all its fragments are placed.
#[inline(always)]
pub fn dedup_result(out: u64, owned: bool) -> u32 {
    out as u32 | if owned { DEDUP_OWNED } else { 0 }
}

/// `align` as the dedup loops see it: a constant 1 when `CHECK_ALIGN` is
/// off, so the alignment tests fold away.
#[inline(always)]
fn fragment_align<const CHECK_ALIGN: bool>(align: u64) -> u64 {
    if CHECK_ALIGN {
        debug_assert!(align > 1);
        align
    } else {
        debug_assert_eq!(align, 1);
        1
    }
}

/// Takes the unique fragments of a section, in output order. The loops below
/// give positions, so that Aeneas can translate them.
trait Sink {
    fn push(&mut self, start: u32, len: u32, out: u32);
}

/// A name's write stream spans many input sections. Only combine records
/// produced by one call: those sources are proven to belong to the same
/// validated `data` mapping, whereas two unrelated mappings may happen to
/// be adjacent in the virtual address space.
struct WriteSink<'a, 'link> {
    data: &'link [u8],
    first: usize,
    writes: Option<&'a mut Vec<MergeWrite<'link>>>,
}

impl<'a, 'link> WriteSink<'a, 'link> {
    #[inline(always)]
    fn new(data: &'link [u8], writes: Option<&'a mut Vec<MergeWrite<'link>>>) -> Self {
        Self { data, first: writes.as_ref().map_or(0, |writes| writes.len()), writes }
    }
}

impl Sink for WriteSink<'_, '_> {
    #[inline(always)]
    fn push(&mut self, start: u32, len: u32, out: u32) {
        if let Some(writes) = self.writes.as_mut() {
            let write = MergeWrite::new(&self.data[start as usize..][..len as usize], out);
            write.push_coalesced(writes, self.first, self.data);
        }
    }
}

/// A table that compares bytes, as the loop below sees it.
trait ExactTable {
    /// The output offset of an entry with the bytes `frag`, which start at
    /// `start` in the section, that is a multiple of `align`. If there is none,
    /// one is added at the first such offset from `end` on, which the table keeps
    /// in 32 bits. Says whether it is new. `end` is borrowed so that only a new
    /// entry loads it.
    fn place(&mut self, hash: u64, start: u32, frag: &[u8], align: u64, end: &u64) -> (u64, bool);
}

/// Each `CHECK_ALIGN` has its own type, and so its own copy of the probe:
/// one that both loops share is not inlined, and took 65% longer.
struct ByteTable<'a, 'link, const CHECK_ALIGN: bool> {
    table: &'a mut HashTable<DedupEntry<'link>>,
    data: &'link [u8],
}

impl<const CHECK_ALIGN: bool> ExactTable for ByteTable<'_, '_, CHECK_ALIGN> {
    #[inline(always)]
    fn place(&mut self, hash: u64, start: u32, frag: &[u8], align: u64, end: &u64) -> (u64, bool) {
        match self.table.entry(hash, |e| e.serves(frag, align - 1), rehash_dedup_entry) {
            hashbrown::hash_table::Entry::Occupied(o) => (o.get().out as u64, false),
            hashbrown::hash_table::Entry::Vacant(vac) => {
                let fresh = align_up(*end, align);
                vac.insert(DedupEntry::new(&self.data[start as usize..][..frag.len()], fresh as u32));
                (fresh, true)
            }
        }
    }
}

/// Deduplicate one content-shard slice. Alignment one is overwhelmingly
/// common (`.debug_str` / `.debug_line_str`), so select that variant once per
/// section rather than testing every hash-table candidate and every new
/// fragment. The strict variant retains the mixed-alignment rule for constant
/// pools which share a canonical output section.
#[inline(never)]
pub fn dedup_fragment_slice<'link, const CHECK_ALIGN: bool>(
    own: (&[FragScan], &[LongFrag]),
    data: &'link [u8],
    table: &mut HashTable<DedupEntry<'link>>,
    output: &[ExactResult],
    align: u64,
    local: &mut u64,
    writes: Option<&mut Vec<MergeWrite<'link>>>,
) {
    let mut sink = WriteSink::new(data, writes);
    let mut table = ByteTable::<CHECK_ALIGN> { table, data };
    dedup_exact::<_, _, CHECK_ALIGN>(own, data, &mut table, output, align, local, &mut sink);
}

#[inline(always)]
fn dedup_exact<T: ExactTable, S: Sink, const CHECK_ALIGN: bool>(
    (own, long): (&[FragScan], &[LongFrag]),
    data: &[u8],
    table: &mut T,
    output: &[ExactResult],
    align: u64,
    local: &mut u64,
    sink: &mut S,
) {
    let align = fragment_align::<CHECK_ALIGN>(align);
    // Empty C strings are by far the most repeated fragment, and they all
    // route to one shard: remember the last one-byte fragment to skip the probe.
    let mut last_byte: Option<(u8, u32)> = None;
    assert_eq!(own.len(), output.len());
    for (scan, slot) in own.iter().zip(output) {
        let (h, in_off, len) = (scan.h, scan.in_off, scan.len(long));
        let frag = &data[in_off as usize..][..len as usize];
        if len == 1
            && let Some((byte, out)) = last_byte
            && frag[0] == byte
        {
            slot.set(out, false);
            continue;
        }
        let (place, owned) = table.place(h, in_off, frag, align, local);
        let out = place as u32;
        if owned {
            *local = place + len as u64;
            sink.push(in_off, len, out);
        }
        if len == 1 {
            last_byte = Some((frag[0], out));
        }
        slot.set(out, owned);
    }
}

/// Giant duplicate-heavy string populations use the same first-occurrence
/// semantics as `dedup_fragment_slice`, but identify equal fragments by
/// their 128-bit hash and length instead of comparing bytes. `SCAN_H2` says
/// the scan recorded each fragment's second hash; otherwise it is computed
/// here from the fragment's bytes. Keep this as a separate hot-loop clone:
/// adding a per-candidate route to the established loop costs smaller links,
/// and also discards that loop's retained PGO data.
#[inline(never)]
pub fn dedup_fragment_slice_long<'link, const CHECK_ALIGN: bool, const SCAN_H2: bool>(
    own: (&[FragScan], &[LongFrag]),
    data: &'link [u8],
    table: &mut long_table::Table,
    output: &[AtomicU32],
    align: u64,
    local: &mut u64,
    writes: Option<&mut Vec<MergeWrite<'link>>>,
) {
    let mut sink = WriteSink::new(data, writes);
    dedup_hashed::<_, CHECK_ALIGN, SCAN_H2>(own, data, table, output, align, local, &mut sink);
}

#[inline(always)]
fn dedup_hashed<S: Sink, const CHECK_ALIGN: bool, const SCAN_H2: bool>(
    (own, long): (&[FragScan], &[LongFrag]),
    data: &[u8],
    table: &mut long_table::Table,
    output: &[AtomicU32],
    align: u64,
    local: &mut u64,
    sink: &mut S,
) {
    let align = fragment_align::<CHECK_ALIGN>(align);
    assert_eq!(own.len(), output.len());
    for (index, (scan, slot)) in own.iter().zip(output).enumerate() {
        if let Some(next) = own.get(index + 8) {
            prefetch_fragment::<SCAN_H2>(table, next, data);
        }
        let len = scan.len(long);
        let frag = &data[scan.in_off as usize..][..len as usize];
        let id = if SCAN_H2 { scan.id() } else { FragScan::identity(merge_hash2(frag), len) };
        let (out, owned) = table.get_or_insert::<CHECK_ALIGN>((scan.h, id), frag, align, local);
        if owned {
            sink.push(scan.in_off, len, out as u32);
        }
        publish(slot, dedup_result(out, owned));
    }
}

/// The join of the shards comes before any result is read.
#[inline(always)]
fn publish(slot: &AtomicU32, result: u32) {
    slot.store(result, Relaxed);
}

#[inline(always)]
fn prefetch_fragment<const SCAN_H2: bool>(table: &long_table::Table, next: &FragScan, data: &[u8]) {
    table.prefetch(next.h);
    #[cfg(target_arch = "x86_64")]
    if !SCAN_H2 {
        let start = next.in_off as usize;
        bald_parallel_write::prefetch_read_at(data, start);
        if next.short_len() > 64 {
            bald_parallel_write::prefetch_read_at(data, start + 64);
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = data;
}

/// One merge section's scan result.
#[derive(Clone, Copy)]
pub struct ScanSec<'link, const OFFSETS: usize> {
    /// The fragments, counting-sorted by shard (stable).
    pub frags: &'link [FragScan],
    /// Where each shard's fragments start, and the end of the last.
    pub offsets: &'link [u32; OFFSETS],
    /// Each fragment's shard (low `ORDER_SHARD_BITS`) and length (high bits,
    /// at most `ORDER_LONG`), in fragment order. A table in that order is
    /// expanded in one pass without going back to the records.
    pub order: &'link [u16],
    /// The fragments of `ORDER_LONG` bytes or more, in fragment order.
    pub long: &'link [LongFrag],
}

pub const ORDER_SHARD_BITS: u32 = 5;
pub const ORDER_LONG: u16 = u16::MAX >> ORDER_SHARD_BITS;

const _: () = assert!(LARGE_MERGE_SHARDS <= 1 << ORDER_SHARD_BITS && SMALL_MERGE_SHARDS <= 1 << ORDER_SHARD_BITS);

/// One fragment as [`ScanSec::in_order`] yields it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OrderedFrag {
    pub shard: usize,
    /// Its record's index in `ScanSec::frags`.
    pub record: usize,
    pub in_off: u32,
    pub len: u32,
}

/// The order entry of a fragment.
#[inline(always)]
pub fn order_entry(shard: usize, len: u32) -> u16 {
    (len.min(u32::from(ORDER_LONG)) as u16) << ORDER_SHARD_BITS | shard as u16
}

impl<'link, const OFFSETS: usize> ScanSec<'link, OFFSETS> {
    /// Shard `shard`'s fragments, in fragment order.
    #[inline]
    pub fn shard(&self, shard: usize) -> &'link [FragScan] {
        &self.frags[self.offsets[shard] as usize..self.offsets[shard + 1] as usize]
    }

    /// Every fragment in input order. They lie end to end from offset zero.
    #[inline]
    pub fn in_order(self) -> InOrder<'link, OFFSETS> {
        InOrder { next: *self.offsets, long: self.long, taken: 0, in_off: 0, order: self.order.iter() }
    }
}

/// [`ScanSec::in_order`].
pub struct InOrder<'link, const OFFSETS: usize> {
    /// The next record of each shard.
    next: [u32; OFFSETS],
    long: &'link [LongFrag],
    taken: usize,
    in_off: u32,
    order: std::slice::Iter<'link, u16>,
}

#[inline(always)]
fn ordered_len(long: &[LongFrag], taken: usize, short: u16) -> (u32, usize) {
    if short == ORDER_LONG { (long[taken].len, taken + 1) } else { (u32::from(short), taken) }
}

impl<const OFFSETS: usize> Iterator for InOrder<'_, OFFSETS> {
    type Item = OrderedFrag;

    #[inline]
    fn next(&mut self) -> Option<OrderedFrag> {
        let entry = *self.order.next()?;
        let shard = usize::from(entry & ((1 << ORDER_SHARD_BITS) - 1));
        let record = self.next[shard] as usize;
        self.next[shard] += 1;
        let short = entry >> ORDER_SHARD_BITS;
        let (len, taken) = ordered_len(self.long, self.taken, short);
        self.taken = taken;
        let fragment = OrderedFrag { shard, record, in_off: self.in_off, len };
        self.in_off += len;
        Some(fragment)
    }
}

/// A scan, whether it came from the warm-relink cache, and whether it
/// recorded its fragments' second hash.
pub type ScanResult<'link, const OFFSETS: usize> = (ScanSec<'link, OFFSETS>, bool, bool);

pub struct ScannedSections<'link, const OFFSETS: usize> {
    pub sections: Vec<ScanResult<'link, OFFSETS>>,
    /// First byte-identical section with the same output name and fragment
    /// grammar. A representative points to itself.
    pub representatives: Vec<MergeInputId>,
    /// Distinct-fragment estimates made during the scan, when complete.
    pub estimates: Option<sketch::NameEstimates<'link>>,
}

pub struct DedupScans<'link, const OFFSETS: usize> {
    pub sections: Vec<ScanSec<'link, OFFSETS>>,
    pub representatives: Vec<MergeInputId>,
    pub estimates: Option<sketch::NameEstimates<'link>>,
    /// Every scan recorded its fragments' second hash.
    pub hashed2: bool,
}

pub enum ScannedSectionsAny<'link> {
    Small(ScannedSections<'link, SMALL_MERGE_OFFSETS>),
    Large(ScannedSections<'link, LARGE_MERGE_OFFSETS>),
}

pub type LargeScan<'link> = ScanResult<'link, LARGE_MERGE_OFFSETS>;
