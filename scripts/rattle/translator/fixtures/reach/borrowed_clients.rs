//! Three clients of existing linker APIs that pass unsized borrows.
use bald_elf_abi::Rela;
use bald_elf_crel::{CompactDecode, CrelTable};
use bald_elf_types::{R_AARCH64_CONDBR19, R_AARCH64_TSTBR14};
use bald_macho_strtab::StringTable;
use bald_output_apply_aarch64::{ApplyInput, apply_with_mode};
use bald_par::Par;
use bald_reloc_records::CompactRela;
use std::mem::MaybeUninit;

fn row(r: &Rela, offset: u64, symbol: u32, kind: u32, addend: i64) {
    assert_eq!(r.sym(), symbol);
    assert_eq!(r.rtype(), kind);
    // Read the same ELF64 bytes from the packed original and the
    // translated record, independent of their field representations.
    let mut expected = [0u8; 24];
    expected[0..8].copy_from_slice(&offset.to_le_bytes());
    expected[8..12].copy_from_slice(&kind.to_le_bytes());
    expected[12..16].copy_from_slice(&symbol.to_le_bytes());
    expected[16..24].copy_from_slice(&addend.to_le_bytes());
    assert_eq!(bytemuck::bytes_of(r), &expected[..]);
}

fn crel() {
    // Offsets scaled by four, a negative addend, changing symbols
    // and a delta that needs a continuation byte.
    let data = [30, 7, 2, 4, 0x7c, 9, 0x7f, 0x8e, 1, 0x7d, 8];
    let table = CrelTable::parse(&data).unwrap();
    assert_eq!(table.count(), 3);
    assert!(table.explicit().is_some());
    let mut full = [MaybeUninit::<Rela>::uninit(); 5];
    let mut small = [MaybeUninit::<CompactRela>::uninit(); 5];
    let full_start = full[1].as_ptr();
    let small_start = small[1].as_ptr();
    let rows = table.full(&mut full[1..4]).unwrap();
    let compact = match table.compact(&mut small[1..4]).unwrap() {
        CompactDecode::Complete(rows) => rows,
        CompactDecode::NeedsFull => panic!("small record did not fit"),
    };
    assert_eq!(rows.maximum, 2);
    assert_eq!(compact.maximum, 2);
    assert_eq!(rows.rows.len(), 3);
    assert_eq!(compact.rows.len(), 3);
    assert_eq!(rows.rows.as_ptr(), full_start);
    assert_eq!(compact.rows.as_ptr(), small_start);
    for (index, (off, sym, kind, addend)) in [(0, 2, 4, -4), (4, 1, 4, -4), (72, 1, 1, 4)].into_iter().enumerate() {
        row(&rows.rows[index], off, sym, kind, addend);
        row(&compact.rows[index].decode(), off, sym, kind, addend);
    }
    assert!(table.full(&mut full[..2]).is_err());
    assert!(table.compact(&mut small[..4]).is_err());
    // The second record's kind is 4096, past the 12-bit limit.
    let wide = CrelTable::parse(&[20, 3, 1, 1, 10, 0xff, 0x1f]).unwrap();
    assert!(matches!(wide.compact(&mut small[..2]).unwrap(), CompactDecode::NeedsFull));
    let rows = wide.full(&mut full[..2]).unwrap();
    row(&rows.rows[0], 0, 1, 1, 0);
    row(&rows.rows[1], 1, 1, 4096, 0);
    let empty = CrelTable::parse(&[0]).unwrap();
    assert_eq!(empty.full(&mut full[..0]).unwrap().rows.len(), 0);
    assert!(matches!(empty.compact(&mut small[..0]).unwrap(), CompactDecode::Complete(_)));
    // On failure no view of partially initialized records may escape.
    for bad in [&[20u8, 0, 7][..], &[12, 7, 0x80], &[12, 0, 1]] {
        let broken = CrelTable::parse(bad).unwrap();
        let n = broken.count();
        assert!(broken.full(&mut full[..n]).is_err());
        assert!(broken.compact(&mut small[..n]).is_err());
    }
    println!("crel shared=3 wide=2 empty=1 rejected=8");
}

fn branches<const BE: bool>() {
    let mut attempts = 0;
    let mut rejected = 0;
    for conditional in [false, true] {
        let kind = if conditional { R_AARCH64_CONDBR19 } else { R_AARCH64_TSTBR14 };
        let limit = if conditional { 1i64 << 20 } else { 1i64 << 15 };
        let bits = if conditional { 19 } else { 14 };
        let message =
            if conditional { "conditional branch out of ±1MB range" } else { "test-branch out of ±32KB range" };
        for lld in [false, true] {
            for displacement in
                [-limit - 4, -limit, -limit + 1, -4, -1, 0, 1, 4, limit - 4, limit - 1, limit, limit + 4]
            {
                let input = ApplyInput {
                    offset: 2,
                    rtype: kind,
                    symbol: displacement + 72,
                    addend: -8,
                    place: 64,
                    thread_pointer: 0,
                    shared: false,
                    got_slot: None,
                    got_addr: 0,
                };
                let initial = 0xd5af_35c7u32;
                let mut bytes = [0xa5u8; 8];
                bytes[2..6].copy_from_slice(&initial.to_le_bytes());
                let mut expected = bytes;
                let calls = std::cell::Cell::new(0usize);
                let diagnose = |why: &str| {
                    calls.set(calls.get() + 1);
                    anyhow::Error::msg(format!("site 2 {why}"))
                };
                let result = apply_with_mode::<BE>(&mut bytes, input, lld, &diagnose);
                if displacement < -limit || displacement >= limit || (conditional && lld && displacement % 4 != 0) {
                    assert_eq!(calls.get(), 1);
                    assert_eq!(result.err().unwrap().to_string(), format!("site 2 {message}"));
                    rejected += 1;
                } else {
                    result.unwrap();
                    assert_eq!(calls.get(), 0);
                    let mask = ((1u32 << bits) - 1) << 5;
                    let word = (initial & !mask) | ((((displacement >> 2) as u32) << 5) & mask);
                    expected[2..6].copy_from_slice(&word.to_le_bytes());
                }
                assert_eq!(bytes, expected);
                attempts += 1;
            }
        }
    }
    assert_eq!((attempts, rejected), (48, 16));
    println!("branch be={BE} calls={attempts} errors={rejected}");
}

fn strings(par: &Par, count: usize, width: usize) {
    let mut names = Vec::new();
    let mut expected = vec![0u8];
    let mut starts = Vec::new();
    for i in 0..count {
        let mut next = vec![0xffu8; width];
        next[0] = 1 + (i % 240) as u8;
        next[1] = 1 + (i / 240) as u8;
        starts.push(expected.len() as u32);
        expected.extend_from_slice(&next);
        expected.push(0);
        names.push(next);
    }
    let table = StringTable::default();
    let mut pending = table.defer();
    for i in 0..count {
        // Pairs intentionally collide. Repeat each lookup while the
        // data is still pending, then once more after committing.
        let hash = (i / 2) as u64;
        assert_eq!(pending.intern::<true>(&names[i], hash).unwrap(), starts[i]);
        assert_eq!(pending.intern::<true>(&names[i], hash).unwrap(), starts[i]);
    }
    let mut committed = pending.commit(par);
    for i in 0..count {
        assert_eq!(committed.intern_hashed(&names[i], (i / 2) as u64).unwrap(), starts[i]);
    }
    // A non-recorded name stays distinct. The lookup also exercises
    // references to the earlier batch after its buffer was committed.
    let mut second = committed.defer();
    assert_eq!(second.intern::<true>(&names[0], 0).unwrap(), 1);
    for _ in 0..2 {
        assert_eq!(second.intern::<false>(b"extra", u64::MAX).unwrap() as usize, expected.len());
        expected.extend_from_slice(b"extra\0");
    }
    assert_eq!(second.commit(par).into_bytes(), expected);
}

fn main() {
    crel();
    branches::<false>();
    branches::<true>();
    for workers in [1usize, 2, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        Par::install(&pool, |par| {
            assert_eq!(rayon::current_num_threads(), workers);
            // At the serial threshold and above it, with 1, 2, 3 or 4
            // live jobs in a four-element array and an uneven final job.
            for (n, width) in [(128, 127), (1, 16384), (2, 8192), (3, 6000), (4, 4100), (1027, 32)] {
                strings(par, n, width);
            }
        });
        println!("strings workers={workers} batches=6 names=1165");
    }
}
