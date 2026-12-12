use super::leb;

#[kani::proof]
#[kani::unwind(11)]
fn signed() {
    check::<true>();
}

#[kani::proof]
#[kani::unwind(11)]
fn unsigned() {
    check::<false>();
}

fn check<const SIGNED: bool>() {
    let bytes: [u8; 10] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 10);
    let mut pos = 0;
    let result = leb::<SIGNED>(&bytes[..len], &mut pos);
    // Build an exact mathematical value in 128 bits, including the sign of the last group.
    let mut value = 0i128;
    let mut consumed = 0;
    for b in bytes {
        if consumed == len {
            break;
        }
        value += i128::from(b & 127) << (7 * consumed);
        consumed += 1;
        if b < 128 {
            if SIGNED && b >= 64 {
                value -= 1i128 << (7 * consumed);
            }
            let fits = if SIGNED { i64::try_from(value).is_ok() } else { u64::try_from(value).is_ok() };
            assert!(result.ok() == fits.then_some(value as u64));
            assert!(pos == consumed);
            return;
        }
    }
    assert!(result.is_err() && pos == len);
}

// Two records with all three deltas present. The second has a continued
// offset. Negative symbol/type deltas can wrap and require wide storage.
#[kani::proof]
#[kani::unwind(3)]
fn accumulated_fields_maximum_and_fallback() {
    use super::{CompactRela, Malformed, Rela, decode_records};
    use std::mem::MaybeUninit;

    let scale = kani::any::<u8>() & 3;
    let first = kani::any::<u8>() & 15;
    let next = kani::any::<u16>() & 2047;
    let [s, t, a, u, v, b]: [u8; 6] = kani::any();
    kani::assume((s | t | a | u | v | b) < 128);
    let bytes = [20 | scale, first << 3 | 7, s, t, a, (next as u8) << 3 | 135, (next >> 4) as u8, u, v, b];
    let signed = |x: u8| i64::from((x << 1) as i8 >> 1);
    let symbol = signed(s) as u32;
    let kind = signed(t) as u32;
    let last_symbol = (signed(s) + signed(u)) as u32;
    let last_kind = (signed(t) + signed(v)) as u32;
    let expected = [
        (u64::from(first) << scale, symbol, kind, signed(a)),
        ((u64::from(first) + u64::from(next)) << scale, last_symbol, last_kind, signed(a) + signed(b)),
    ];
    let maximum = symbol.max(last_symbol);
    let mut full = [MaybeUninit::<Rela>::uninit(); 2];
    let mut compact = [MaybeUninit::<CompactRela>::uninit(); 2];
    // Enter the production loop just after the header, avoiding the
    // public wrappers' error formatting and allocation.
    let header = u64::from(bytes[0]);
    assert!(decode_records(&bytes, 1, header, &mut full, Ok).ok() == Some(maximum));
    let fits = maximum < 1 << 20 && kind.max(last_kind) < 1 << 12;
    let result =
        decode_records(&bytes, 1, header, &mut compact, |row| CompactRela::encode(row).ok_or(Malformed::WideRecord));
    if fits {
        assert!(result.ok() == Some(maximum));
    } else {
        assert!(matches!(result, Err(Malformed::WideRecord)));
    }
    for i in 0..2 {
        let fields = |r: Rela| (r.r_offset, r.sym(), r.rtype(), r.r_addend);
        // SAFETY: successful decoding initializes the entire destination.
        assert!(fields(unsafe { full[i].assume_init() }) == expected[i]);
        if fits {
            // SAFETY: all compact conversions succeeded.
            assert!(fields(unsafe { compact[i].assume_init() }.decode()) == expected[i]);
        }
    }
}

// The table still performs its actual parsing, stores and publication.
// Keep the existing decoder errors instead of formatting/boxing them.
#[allow(dead_code, reason = "only the tested entry points are used in this fixture")]
mod table {
    use super::super::{CompactRela, Malformed, MaybeUninit, Rela, decode_records, leb};

    type Result<T> = std::result::Result<T, Malformed>;

    fn int_context(_: std::num::TryFromIntError, _: &str) -> Malformed {
        panic!("a two-record count always fits usize")
    }

    // Only exercise preallocated destinations. Keep the real spare
    // capacity element type, and track logical lengths independently.
    pub(super) struct Vec<T> {
        slots: [MaybeUninit<T>; 2],
        len: usize,
    }
    impl<T: Copy> Vec<T> {
        pub(super) fn reused(old: T) -> Self {
            Self { slots: [MaybeUninit::new(old); 2], len: 2 }
        }
        fn with_capacity(n: usize) -> Self {
            assert!(n == 2);
            Self { slots: [MaybeUninit::uninit(); 2], len: 0 }
        }
        fn clear(&mut self) {
            self.len = 0;
        }
        fn reserve(&self, n: usize) {
            assert!(n <= self.slots.len() - self.len);
        }
        fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<T>] {
            &mut self.slots[self.len..]
        }
        unsafe fn set_len(&mut self, n: usize) {
            assert!(self.len == 0 && n == self.slots.len());
            self.len = n;
        }
        pub(super) fn len(&self) -> usize {
            self.len
        }
        pub(super) fn row(&self, index: usize) -> T {
            assert!(index < self.len);
            // SAFETY: reused starts with initialized sentinel rows.
            unsafe { self.slots[index].assume_init() }
        }
    }

    include!("table.rs");
}

// A reused destination starts with two impossible offsets. The production
// loop has one store per mutable slice element. A missing or aliased store
// leaves a sentinel behind even when the two expected rows are identical.
#[kani::proof]
#[kani::unwind(3)]
fn both_vectors_publish_only_complete_tables() {
    use super::{CompactRela, Malformed, Rela};
    use table::{CompactDecode, CrelTable};

    let scale = kani::any::<u8>() & 3;
    let first = kani::any::<u8>() & 15;
    let next = kani::any::<u16>() & 2047;
    let byte = || kani::any::<u8>() & 127;
    let [s, t, a, u, v, b] = [byte(), byte(), byte(), byte(), byte(), byte()];
    let bytes = [20 | scale, first << 3 | 7, s, t, a, (next as u8) << 3 | 135, (next >> 4) as u8, u, v, b];
    let cut = kani::any_where(|n: &usize| *n <= bytes.len());
    let parsed = CrelTable::parse(&bytes[..cut]);
    assert!(parsed.is_ok() == (cut >= 3));
    let Ok(table) = parsed else {
        assert!(matches!((cut, parsed), (0, Err(Malformed::TruncatedLeb)) | (1..=2, Err(Malformed::TruncatedRecords))));
        kani::cover!(cut == 0, "truncated header");
        return;
    };
    let signed = |x: u8| if x < 64 { i64::from(x) } else { i64::from(x) - 128 };
    let expected = [
        (u64::from(first) << scale, signed(s) as u32, signed(t) as u32, signed(a)),
        (
            (u64::from(first) + u64::from(next)) << scale,
            (signed(s) + signed(u)) as u32,
            (signed(t) + signed(v)) as u32,
            signed(a) + signed(b),
        ),
    ];
    let fits = |i: usize| expected[i].1 < 1 << 20 && expected[i].2 < 1 << 12;
    let fallback = (cut >= 5 && !fits(0)) || (cut == 10 && !fits(1));
    let complete = cut == 10 && !fallback;
    let sentinel = Rela { r_offset: u64::from(u32::MAX), r_info: 0, r_addend: 0 };
    let mut compact = table::Vec::reused(CompactRela::encode(sentinel).unwrap());
    let mut full = table::Vec::reused(sentinel);
    let result = table.compact_vec(&mut compact);
    assert!(matches!(result, Ok(CompactDecode::NeedsFull)) == fallback);
    assert!(matches!(result, Ok(CompactDecode::Complete(()))) == complete);
    assert!(compact.len() == if complete { 2 } else { 0 });
    let wide = table.full_vec(&mut full);
    assert!(wide.is_ok() == (cut == 10));
    assert!(full.len() == if cut == 10 { 2 } else { 0 });
    let truncated = |error| match error {
        Malformed::TruncatedRecord => cut == 5,
        Malformed::TruncatedLeb => cut != 5,
        _ => false,
    };
    if let Err(error) = wide {
        assert!(truncated(error));
    }
    if let Err(error) = result {
        assert!(truncated(error));
    }
    if cut == 10 {
        let fields = |r: Rela| (r.r_offset, r.sym(), r.rtype(), r.r_addend);
        for i in 0..2 {
            assert!(fields(full.row(i)) == expected[i]);
            if complete {
                assert!(fields(compact.row(i).decode()) == fields(full.row(i)));
            }
        }
    }
    kani::cover!(cut == 5 && fits(0), "missing second record");
    kani::cover!(cut == 9 && fits(0), "second addend truncated");
    kani::cover!(cut == 10 && fits(0) && !fits(1), "late fallback with one filled slot");
    kani::cover!(cut == 5 && !fits(0), "early fallback then full decoder error");
    kani::cover!(complete && expected[0] != expected[1], "two different compact rows");
}
