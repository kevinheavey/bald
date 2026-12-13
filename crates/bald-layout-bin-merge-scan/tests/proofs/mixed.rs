mod cached {
    use crate::{FragScan, FragmentId, MERGE_SCAN_HASHED2, SMALL_MERGE_OFFSETS, ScanSec, SectionId};
    use bald_input_cache_merge_scan::{MergeScanEncodePlan, ProofSection};

    // Only file lookup and the input section bytes are fixtures. Run the
    // production decoder and its complete offset, range and ID checks.
    type CacheRead<'a> = &'a [u8];
    fn mergescan<'a>(cache: CacheRead<'a>, name: &str) -> Option<&'a [u8]> {
        assert!(name == "a");
        Some(cache)
    }
    struct ObjectFile<'a> {
        name: &'a str,
    }
    impl ObjectFile<'_> {
        fn section_bytes(&self, i: usize) -> Result<&'static [u8], ()> {
            match i {
                7 => Ok(&[0; 64]),
                11 => Ok(&[]),
                _ => Err(()),
            }
        }
    }
    include!("../../src/cached.rs");

    // Scan the same 16 pairs in four short runs so the decoder can
    // use a smaller bound on its nested section and fragment loops.
    fn descending_offsets(offsets: &[u32]) -> bool {
        assert!(offsets.len() == 17);
        let run = |i: usize| {
            offsets[i] > offsets[i + 1]
                || offsets[i + 1] > offsets[i + 2]
                || offsets[i + 2] > offsets[i + 3]
                || offsets[i + 3] > offsets[i + 4]
        };
        run(0) || run(4) || run(8) || run(12)
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn grouped_comparisons_cover_each_shard_boundary() {
        let offsets: [u32; 17] = kani::any();
        let desc = crate::descending_offsets(&offsets);
        assert!(desc == descending_offsets(&offsets));
        kani::cover!(!desc && offsets[0] == offsets[16], "empty shards");
        kani::cover!(desc && offsets[15] > offsets[16], "final boundary out of order");
    }

    #[repr(align(8))]
    struct Blob([u8; 200]);

    // For one full section and one empty section, the section headers
    // are fixed independently of the payload. The populated row's 28-byte
    // record puts the next header off alignment if the full row comes first.
    struct Input {
        h: u64,
        h2: u64,
        shard: usize,
        offsets: [u32; 17],
        flags: [bool; 2],
    }

    impl Input {
        fn new() -> Self {
            let h: u64 = kani::any();
            let shard = ((h >> 32) & 15) as usize;
            let at = |i: usize| u32::from(i > shard);
            let offsets = [
                0,
                at(1),
                at(2),
                at(3),
                at(4),
                at(5),
                at(6),
                at(7),
                at(8),
                at(9),
                at(10),
                at(11),
                at(12),
                at(13),
                at(14),
                at(15),
                1,
            ];
            Self { h, h2: kani::any(), shard, offsets, flags: kani::any() }
        }

        fn dual(&self) -> bool {
            self.flags[0] && self.flags[1]
        }

        fn image(&self, empty_first: bool) -> (Blob, usize) {
            let (full, empty, frag, len) = if empty_first { (88, 8, 168, 196) } else { (8, 116, 88, 192) };
            let mut data = Blob([0xa5; 200]);
            let b = &mut data.0;
            b[0..4].copy_from_slice(&2u32.to_le_bytes());
            b[4..8].copy_from_slice(&(68u32 | u32::from(self.dual()) << 31).to_le_bytes());
            b[empty..empty + 4].copy_from_slice(&11u32.to_le_bytes());
            b[empty + 4..empty + 76].copy_from_slice(&[0; 72]);
            b[full..full + 4].copy_from_slice(&7u32.to_le_bytes());
            b[full + 4..full + 8].copy_from_slice(&1u32.to_le_bytes());
            b[full + 8..full + 76].copy_from_slice(bytemuck::cast_slice(&self.offsets));
            b[frag..frag + 8].copy_from_slice(&self.h.to_ne_bytes());
            b[frag + 8..frag + 16].copy_from_slice(&self.h2.to_ne_bytes());
            b[frag + 16..frag + 24].copy_from_slice(&[0; 8]);
            b[frag + 24..frag + 28].copy_from_slice(&64u32.to_ne_bytes());
            (data, len)
        }
    }

    // Check every output byte, including untouched padding. Decoder checks
    // below take this same image with the same arbitrary hashes and flags.
    fn encoded_byte(empty_first: bool) -> usize {
        let input = Input::new();
        let (expected, len) = input.image(empty_first);
        let record = FragScan { h: input.h, h2: input.h2, fi: FragmentId::from_usize_unchecked(0), in_off: 0, len: 64 };
        let frags = [bytemuck::cast::<_, [u8; 28]>(record)];
        let full = ProofSection {
            shndx: SectionId::from_u32(7),
            offsets: bytemuck::cast_slice(&input.offsets),
            frags: &frags,
            hashed2: input.flags[0],
        };
        let empty =
            ProofSection { shndx: SectionId::from_u32(11), offsets: &[0; 68], frags: &[], hashed2: input.flags[1] };
        let sections = if empty_first { [empty, full] } else { [full, empty] };
        let plan = MergeScanEncodePlan::new(&sections).unwrap();
        assert!(plan.encoded_len() == len);
        let mut data = Blob([0xa5; 200]);
        assert!(plan.encode_into(&mut data.0[..len]).is_some());
        let byte = usize::from(kani::any_where(|i: &u8| *i < 200));
        assert!(data.0[byte] == expected.0[byte]);
        byte
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn empty_first_matches_the_wire_image() {
        let byte = encoded_byte(true);
        kani::cover!(byte == 164, "padding before final record");
        kani::cover!(byte == 195, "last byte of the final record");
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn populated_first_matches_the_wire_image() {
        let byte = encoded_byte(false);
        kani::cover!(byte == 116, "unaligned second header");
        kani::cover!(byte == 191, "last offset of the empty row");
    }

    fn decode(empty_first: bool, populated: bool) -> (usize, bool) {
        let input = Input::new();
        let (image, len) = input.image(empty_first);
        let blob = &image.0[..len];
        let i = usize::from(kani::any_where(|i: &u8| *i < 17));
        let Input { h, h2, shard, .. } = input;
        let both = input.dual();
        let obj = ObjectFile { name: "a" };
        let id = SectionId::from_u32(if populated { 7 } else { 11 });
        let result = cached_merge_scan::<SMALL_MERGE_OFFSETS>(blob, &obj, id);
        assert!(result.is_some());
        let ((rows, ends), dual) = result.unwrap();
        assert!(dual == both);
        assert!(rows.len() == usize::from(populated));
        assert!(ends[i] == u32::from(populated && i > shard));
        if populated {
            let entry = rows[0];
            assert!(entry.h == h && entry.h2 == h2);
            assert!(entry.fi.index() == 0 && entry.in_off == 0 && entry.len == 64);
        }
        assert!(cached_merge_scan::<{ crate::LARGE_MERGE_OFFSETS }>(blob, &obj, id).is_none());
        (shard, dual)
    }

    #[kani::proof]
    #[kani::unwind(3)]
    fn decode_populated_after_empty() {
        let (shard, dual) = decode(true, true);
        kani::cover!(dual && shard == 15, "last shard after empty section");
    }

    #[kani::proof]
    #[kani::unwind(3)]
    fn decode_empty_at_start() {
        let (_, dual) = decode(true, false);
        kani::cover!(!dual, "empty first row");
    }

    #[kani::proof]
    #[kani::unwind(3)]
    fn decode_empty_after_populated() {
        let (shard, dual) = decode(false, false);
        kani::cover!(!dual && shard == 0, "empty section after unaligned end");
    }

    #[kani::proof]
    #[kani::unwind(3)]
    fn decode_populated_at_start() {
        let (shard, dual) = decode(false, true);
        kani::cover!(dual && shard == 0, "populated first row");
    }
}
