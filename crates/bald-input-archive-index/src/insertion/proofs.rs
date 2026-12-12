// The libc memchr boundary is modeled by a scalar forward scan. The
// reference separately computes the next terminator for each possible start
// in a single reverse pass.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn first(needle: u8, bytes: &[u8]) -> Option<usize> {
    assert!(needle == 0 && bytes.len() <= 6);
    match bytes {
        [0, ..] => Some(0),
        [_, 0, ..] => Some(1),
        [_, _, 0, ..] => Some(2),
        [_, _, _, 0, ..] => Some(3),
        [_, _, _, _, 0, ..] => Some(4),
        [_, _, _, _, _, 0] => Some(5),
        _ => None,
    }
}

// The parser operates on six ranlib rows and a six-byte table. Replace
// only growable storage with checked inline slots. The production code
// reads the counts, slices the table and selects each start and endpoint.
struct Vec<T> {
    slots: [T; 6],
    used: usize,
}
impl<T: Copy + Default> Vec<T> {
    fn with_capacity(capacity: usize) -> Self {
        assert!(capacity <= 6);
        Self { slots: [T::default(); 6], used: 0 }
    }
    fn push(&mut self, value: T) {
        self.slots[self.used] = value;
        self.used += 1;
    }
}
impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.slots[..self.used]
    }
}
include!("bsd.rs");

// The parser can only exhaust 24 bytes of scan budget in six rows if a
// name has length five. Assert the exact table shape at every switch.
// The proof below checks the production builder on all six-byte tables.
fn index_nuls(strings: &[u8]) -> Vec<usize> {
    assert!(strings.len() == 6 && strings[5] == 0);
    assert!(strings[0] != 0 && strings[1] != 0 && strings[2] != 0 && strings[3] != 0 && strings[4] != 0);
    let mut result = Vec::with_capacity(1);
    result.push(5);
    result
}

#[kani::proof]
#[kani::stub(bald_byte_search::find, first)]
#[kani::unwind(7)]
fn ranlib_nul_index_matches_each_terminator() {
    let table: [u8; 6] = kani::any();
    let found = super::index_nuls(&table);
    let mut n = 0;
    for (i, &byte) in table.iter().enumerate() {
        if byte == 0 {
            assert!(found.get(n) == Some(&i));
            n += 1;
        }
    }
    assert!(found.len() == n);
    kani::cover!(n == 6, "all positions are terminators");
    kani::cover!(n == 1 && table[5] == 0, "only the final byte terminates");
    kani::cover!(n == 0, "unterminated table");
}

#[kani::proof]
#[kani::stub(bald_byte_search::find, first)]
#[kani::unwind(7)]
fn six_ranlib_rows_share_the_indexed_string_table() {
    let little: bool = kani::any();
    let word = |x: u32| if little { x.to_le_bytes() } else { x.to_be_bytes() };
    // Five rows share a name. The sixth can start at any offset and
    // exercises both the direct scan and the indexed lookup.
    let offsets = [0u32, 0, 0, 0, 0, kani::any()];
    let strings: [u8; 6] = kani::any();
    let mut image = [0u8; 62];
    image[..4].copy_from_slice(&word(48));
    for (i, offset) in offsets.into_iter().enumerate() {
        let at = 4 + 8 * i;
        image[at..at + 4].copy_from_slice(&word(offset));
    }
    image[52..56].copy_from_slice(&word(6));
    image[56..].copy_from_slice(&strings);
    let len = kani::any_where(|n: &usize| *n <= 62);
    // bsd tries little endian before big endian. An incomplete count
    // rejects both; a complete 48-byte ranlib count in the opposite
    // byte order cannot possibly leave room for the string table count.
    // Check the only candidate that can succeed for each wire order.
    if len >= 4 {
        let count = image[..4].try_into().unwrap();
        let other = if little { u32::from_be_bytes(count) } else { u32::from_le_bytes(count) };
        assert!(u64::from(other) + 8 > len as u64);
    }
    let result = bsd_endian(&image[..len], little);
    let mut ends = [None; 6];
    let mut end = None;
    for i in (0..6).rev() {
        if strings[i] == 0 {
            end = Some(i);
        }
        ends[i] = end;
    }
    let mut valid = len == 62;
    for start in offsets {
        valid &= start < 6 && ends[start as usize].is_some();
    }
    assert!(result.is_some() == valid);
    kani::cover!(len == 3, "truncated ranlib count");
    kani::cover!(len == 55, "truncated string table count");
    kani::cover!(len == 62 && offsets[5] == 6, "out of range start");
    kani::cover!(len == 62 && offsets[5] == 5 && strings[5] != 0, "missing terminator");
    let Some(names) = result else { return };
    assert!(names.len() == 6);
    let row = kani::any_where(|n: &usize| *n < 6);
    let start = offsets[row] as usize;
    let name = names[row];
    assert!(name.len() == ends[start].unwrap() - start);
    assert!(name.as_ptr() == image[56 + start..].as_ptr());
    // 25 bytes scanned exceeds the 24-byte budget. The last row must
    // use the NUL index, including when it begins at that NUL.
    let switch = offsets[..5].iter().all(|&x| x == 0) && ends[0] == Some(5) && offsets[5] == 5 && row == 5;
    kani::cover!(little && switch, "little endian indexed empty name");
    kani::cover!(!little && switch, "big endian indexed empty name");
}
