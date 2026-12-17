use bald_binary_read::endian::{ByteOrder, Le};
pub mod long_table;
pub mod sketch;

use core::mem::size_of;
use std::hash::Hasher;
use std::num::NonZeroU32;

use hashbrown::HashTable;
use rustc_hash::FxHasher;

use bald_arithmetic::align_up_pow2 as align_up;
use bald_layout_merge_types::{MergeFrag, MergeWrite};
use bald_parallel_write::SharedInit;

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

/// Index of one fragment within an input merge section.
#[repr(transparent)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FragmentId(u32);

impl FragmentId {
    /// Construct after the containing section's fragment count has been
    /// proven to fit the compact scan representation.
    #[inline(always)]
    pub const fn from_usize_unchecked(index: usize) -> Self {
        debug_assert!(index <= u32::MAX as usize);
        Self(index as u32)
    }

    #[inline(always)]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

const _: [(); 4] = [(); size_of::<FragmentId>()];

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

/// One scanned fragment: its two independent hashes, original index within
/// the section (offset maps are built in original order), and byte range.
/// The giant-link dedup treats equal 128-bit hashes and lengths as equal
/// bytes, so it never reads either copy of a duplicate.
#[repr(C, packed)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FragScan {
    pub h: u64,
    pub h2: u64,
    pub fi: FragmentId,
    pub in_off: u32,
    pub len: u32,
}

const _: [(); 28] = [(); size_of::<FragScan>()];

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

/// One distinct fragment in a shard/output-name transient dedup table. The
/// input files stay mapped for the link, so pointer + length represents the
/// fragment. The table's Swiss control bytes retain the routing hash; exact
/// bytes confirm the rare tag collision.
#[repr(C)]
pub struct DedupEntry {
    frag: *const u8,
    len: u32,
    out: u32,
}

const _: [(); 16] = [(); size_of::<DedupEntry>()];

/// Hashbrown asks for an entry hasher only when a table outgrows its fragment
/// census estimate. Keeping that recovery path outlined prevents it from
/// inflating the usual no-growth dedup loop.
#[cold]
#[inline(never)]
fn rehash_dedup_entry(e: &DedupEntry) -> u64 {
    // SAFETY: every entry points into an input mapping that lives for the
    // entire link, and `len` was validated before the entry was inserted.
    let frag = unsafe { std::slice::from_raw_parts(e.frag, e.len as usize) };
    let mut h = FxHasher::default();
    h.write(frag);
    h.finish()
}

/// Set in a dedup result when the fragment owns its output bytes; the other
/// bits hold its shard-local output offset.
pub const DEDUP_OWNED: u32 = 1 << 31;

/// Where one giant-link shard slice's dedup results go: the shared result
/// slots and the slot of the slice's first fragment. Results follow scan
/// order, so each shard fills one contiguous run instead of scattering
/// records by original index (cache lines written by several shards).
pub type DedupResults<'a> = (SharedInit<'a, u32>, usize);

#[inline(always)]
pub fn dedup_result(out: u64, owned: bool) -> u32 {
    debug_assert!(out < u64::from(DEDUP_OWNED));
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

/// Deduplicate one content-shard slice. Alignment one is overwhelmingly
/// common (`.debug_str` / `.debug_line_str`), so select that variant once per
/// section rather than testing every hash-table candidate and every new
/// fragment. The strict variant retains the mixed-alignment rule for constant
/// pools which share a canonical output section.
#[inline(never)]
pub fn dedup_fragment_slice<'link, const CHECK_ALIGN: bool>(
    own: &[FragScan],
    data: &'link [u8],
    table: &mut HashTable<DedupEntry>,
    (output, shard): (SharedInit<'_, MergeFrag>, u8),
    align: u64,
    local: &mut u64,
    mut writes: Option<&mut Vec<MergeWrite<'link>>>,
) {
    let align = fragment_align::<CHECK_ALIGN>(align);
    // A name's write stream spans many input sections. Only combine records
    // produced by this call: those sources are proven to belong to the same
    // validated `data` mapping, whereas two unrelated mappings may happen to
    // be adjacent in the virtual address space.
    let first_write = writes.as_ref().map_or(0, |writes| writes.len());
    // Empty C strings are by far the most repeated fragment, and they all
    // route to one shard: remember the last one-byte fragment to skip the probe.
    let mut last_byte: Option<(u8, u32)> = None;
    for &FragScan { h, fi, in_off, len, .. } in own {
        debug_assert!(in_off as usize + len as usize <= data.len());
        // Fresh scans construct each range while walking `data`; cached scans
        // validate it once at decode.
        let frag = unsafe { std::slice::from_raw_parts(data.as_ptr().add(in_off as usize), len as usize) };
        if len == 1
            && let Some((byte, out)) = last_byte
            && frag[0] == byte
        {
            // SAFETY: `fi < output.len`, and this shard is the only writer.
            unsafe {
                output.write(fi.index(), MergeFrag { in_off, out_off: out, len, owned: false, shard });
            }
            continue;
        }
        let (out, owned) = match table.entry(
            h,
            |e| {
                e.len == len
                    // Equal bytes are interchangeable only when the existing
                    // placement satisfies this input section's alignment.
                    // The shard base is aligned to the output section's
                    // maximum alignment, so the shard-local test is exact.
                    && (!CHECK_ALIGN || (e.out as u64) & (align - 1) == 0)
                    // SAFETY: the pointer addresses `data`, whose input
                    // mapping lives for the whole link.
                    && unsafe { std::slice::from_raw_parts(e.frag, e.len as usize) == frag }
            },
            rehash_dedup_entry,
        ) {
            hashbrown::hash_table::Entry::Occupied(o) => (o.get().out as u64, false),
            hashbrown::hash_table::Entry::Vacant(vac) => {
                let o = align_up(*local, align);
                *local = o + len as u64;
                vac.insert(DedupEntry { frag: frag.as_ptr(), len, out: o as u32 });
                if let Some(writes) = writes.as_mut() {
                    let write = MergeWrite::new(frag, o as u32);
                    // SAFETY: every record since `first_write` points into
                    // this input section's `data` slice.
                    unsafe { write.push_coalesced(writes, first_write) };
                }
                (o, true)
            }
        };
        if len == 1 {
            last_byte = Some((frag[0], out as u32));
        }
        debug_assert!(fi.index() < output.len());
        // SAFETY: `fi < output.len`, and this shard is the only writer of this slot.
        unsafe {
            output.write(fi.index(), MergeFrag { in_off, out_off: out as u32, len, owned, shard });
        }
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
    own: &[FragScan],
    data: &'link [u8],
    table: &mut long_table::Table<'link>,
    (output, first): DedupResults<'_>,
    align: u64,
    local: &mut u64,
    mut writes: Option<&mut Vec<MergeWrite<'link>>>,
) {
    let align = fragment_align::<CHECK_ALIGN>(align);
    let first_write = writes.as_ref().map_or(0, |writes| writes.len());
    for (index, &FragScan { h, h2, in_off, len, .. }) in own.iter().enumerate() {
        if let Some(next) = own.get(index + 8) {
            table.prefetch(next.h);
            #[cfg(target_arch = "x86_64")]
            if !SCAN_H2 {
                use core::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
                // SAFETY: scans validate the full fragment range. These hints
                // only name bytes in that range (or its legal one-past
                // pointer when empty); they neither read past the mapping nor
                // change contents.
                unsafe {
                    let address = data.as_ptr().add(next.in_off as usize);
                    _mm_prefetch(address.cast(), _MM_HINT_T0);
                    if next.len > 64 {
                        _mm_prefetch(address.add(64).cast(), _MM_HINT_T0);
                    }
                }
            }
        }
        debug_assert!(in_off as usize + len as usize <= data.len());
        // SAFETY: fresh scans construct the range and cached scans validate it.
        let frag = unsafe { std::slice::from_raw_parts(data.as_ptr().add(in_off as usize), len as usize) };
        let h2 = if SCAN_H2 { h2 } else { merge_hash2(frag) };
        let (out, owned) = table.get_or_insert::<CHECK_ALIGN>((h, h2), frag, align, local);
        if owned && let Some(writes) = writes.as_mut() {
            let write = MergeWrite::new(frag, out as u32);
            // SAFETY: this call's records point into the same input section.
            unsafe { write.push_coalesced(writes, first_write) };
        }
        debug_assert!(first + index < output.len());
        // SAFETY: the slot is in bounds, and this shard is its only writer.
        unsafe { output.write(first + index, dedup_result(out, owned)) };
    }
}

/// One merge section's scan result: fragments counting-sorted by shard
/// (stable), plus the shard boundary offsets.
pub type ScanSec<'link, const OFFSETS: usize> = (&'link [FragScan], &'link [u32; OFFSETS]);

/// Each fragment's shard (low `ORDER_SHARD_BITS`) and length (high bits, or
/// `ORDER_LONG` when the scan record must supply it), in fragment order.
/// Giant links record it so a table expands in one sequential pass instead
/// of re-reading the shard-sorted scan records.
pub type FragOrder<'link> = Option<&'link [u16]>;
pub const ORDER_SHARD_BITS: u32 = 5;
pub const ORDER_LONG: u16 = u16::MAX >> ORDER_SHARD_BITS;

/// A scan, whether it came from the warm-relink cache, whether it recorded
/// its fragments' second hash (`FragScan::h2`), and its fragment order.
pub type ScanResult<'link, const OFFSETS: usize> = (ScanSec<'link, OFFSETS>, bool, bool, FragOrder<'link>);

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
    pub orders: Vec<FragOrder<'link>>,
    pub representatives: Vec<MergeInputId>,
    pub estimates: Option<sketch::NameEstimates<'link>>,
    /// Every scan recorded its fragments' second hash (`FragScan::h2`).
    pub hashed2: bool,
}

pub enum ScannedSectionsAny<'link> {
    Small(ScannedSections<'link, SMALL_MERGE_OFFSETS>),
    Large(ScannedSections<'link, LARGE_MERGE_OFFSETS>),
}

pub type LargeScan<'link> = ScanResult<'link, LARGE_MERGE_OFFSETS>;
