use super::{PIECE, piece_offset};

// Observe the newly visited entry and an arbitrary earlier entry at
// their original queue indices. A sweep step writes flags only for the
// current entry and the owner of the prior maximum end.
struct Flags {
    new: usize,
    watch: usize,
    owner: Option<usize>,
    new_alone: bool,
    still_alone: bool,
    other: bool,
}

impl std::ops::Index<usize> for Flags {
    type Output = bool;

    fn index(&self, _: usize) -> &bool {
        unreachable!()
    }
}

impl std::ops::IndexMut<usize> for Flags {
    fn index_mut(&mut self, i: usize) -> &mut bool {
        assert!(i == self.new || Some(i) == self.owner);
        if i == self.new {
            &mut self.new_alone
        } else if i == self.watch {
            &mut self.still_alone
        } else {
            &mut self.other
        }
    }
}

// The sweep consumes a sorted permutation of nonempty writes whose
// exclusive ends fit. The maximum end is witnessed by one earlier
// entry, and every earlier write still alone is that owner or ends
// before its start. Check the base, preservation and flags at exit.
#[kani::proof]
#[kani::unwind(2)]
fn sorted_write_sweep_marks_both_sides_of_every_collision() {
    let (i, watch, owner): (usize, usize, usize) = kani::any();
    let (base, old_end, start, end, at, len): (u64, u64, u64, u64, u64, usize) = kani::any();
    let (empty, was_alone): (bool, bool) = kani::any();
    kani::assume(len != 0 && len <= isize::MAX as usize && at.checked_add(len as u64).is_some());
    kani::assume(i != watch && i != owner);
    if !empty {
        kani::assume(base < old_end && base <= at);
        kani::assume(start < end && end <= old_end && start <= at);
        if watch == owner {
            kani::assume(start == base && end == old_end);
        } else {
            kani::assume(!was_alone || end <= base);
        }
    }
    let mut reach = if empty { 0 } else { old_end };
    let mut furthest = (!empty).then_some(owner);
    let mut alone = Flags { new: i, watch, owner: furthest, new_alone: true, still_alone: was_alone, other: true };
    extend_sweep!(alone, reach, furthest, i, at, len);

    let finish = at + len as u64;
    let meets = |s: u64, e: u64| (s..e).contains(&at.max(s)) && (at..finish).contains(&at.max(s));
    let conflict = !empty && meets(base, old_end);
    assert!(alone.new_alone != conflict);
    let extends = empty || finish > old_end;
    assert!(reach == if extends { finish } else { old_end });
    assert!(furthest == Some(if extends { i } else { owner }));
    let next_start = if extends { at } else { base };
    assert!(finish <= reach && (!alone.new_alone || furthest == Some(i)));
    if !empty {
        assert!(alone.still_alone == (was_alone && !meets(start, end)));
        assert!(end <= reach && (!alone.still_alone || furthest == Some(watch) || end <= next_start));
        assert!(!meets(start, end) || (!alone.new_alone && !alone.still_alone));
    }
    kani::cover!(empty && i > 65535 && alone.new_alone, "start with a late queue entry");
    kani::cover!(!empty && was_alone && watch == owner && at == old_end && alone.new_alone, "touching");
    kani::cover!(conflict && was_alone && watch == owner && end == finish, "coincident ends");
    kani::cover!(conflict && extends && at > base && watch == owner, "extend an overlapping run");
    kani::cover!(conflict && !was_alone && watch != owner && meets(start, end), "three writes meet");
    kani::cover!(!empty && alone.still_alone && watch != owner && conflict, "earlier isolated write");
}

// A piece belongs to the write that generated it, without extending
// that write's footprint. Check the unique inverse for every byte and
// separation from any later piece, including a short final piece.
#[kani::proof]
fn every_parallel_piece_preserves_its_parent_byte_and_extent() {
    let (at, len, index, later): (u64, usize, usize, usize) = kani::any();
    kani::assume(index < len && len <= isize::MAX as usize && at.checked_add(len as u64).is_some());
    let n = index / PIECE;
    let within = index % PIECE;
    let count = len.div_ceil(PIECE);
    let start = piece_offset(at, n);
    let amount = PIECE.min(len - n * PIECE);
    let end = start + amount as u64;
    assert!(n < count && within < amount);
    assert!(start + within as u64 == at + index as u64);
    assert!(start >= at && end <= at + len as u64);
    assert!((n == 0) == (start == at));
    assert!((n + 1 == count) == (end == at + len as u64));
    if n < later && later < count {
        let other = piece_offset(at, later);
        assert!(end <= other && (end == other) == (later == n + 1));
        kani::cover!(later > 65535 && later > n + 1, "distant pieces may run concurrently");
    }
    kani::cover!(n > 65535 && amount == 1 && end == u64::MAX, "last byte of a large high write");
    kani::cover!(n == 1 && amount == PIECE && index == PIECE, "first byte of the second full piece");
    kani::cover!(count == 1 && within + 1 == amount && amount < PIECE, "short write");
}

// Observe a real raw copy, including arbitrary out-of-file offsets,
// the first byte past the logical file, and a guard on either side.
#[kani::proof]
#[kani::unwind(10)]
fn one_mapped_write_checks_the_whole_range_before_copying() {
    let before: [u8; 18] = kani::any();
    let payload: [u8; 8] = kani::any();
    let mut file = before;
    let (length, len, at, q): (usize, usize, u64, usize) = kani::any();
    kani::assume(length <= 16 && len <= 8 && q < file.len());
    let base = file[1..].as_mut_ptr() as usize;
    // SAFETY: 16 writable bytes after the guard, with a separate source.
    let put = |bytes: &[u8], at: u64| unsafe { mapped_write!(base, length, bytes, at, ()) };
    let stored = put(&payload[..len], at).is_ok();
    let end = u128::from(at) + len as u128;
    assert!(stored == (end <= length as u128));
    let hit = stored && q as u128 > u128::from(at) && q as u128 <= end;
    let expected = if hit { payload[q - 1 - at as usize] } else { before[q] };
    assert!(file[q] == expected);
    kani::cover!(stored && len == 8 && hit && q == length && file[q] != before[q], "exact final addend");
    kani::cover!(!stored && end == length as u128 + 1 && q == length && length > 0, "one byte short");
    kani::cover!(!stored && end > u128::from(u64::MAX), "wrapped end");
    kani::cover!(stored && len == 0 && at == length as u64, "empty at end");
    kani::cover!(stored && q == 17 && at == 8 && len == 8, "right guard");
}

// Take any sorted permutation, including unstable equal-key order.
// Each row is a complete little-endian ELF64 value. At this size the
// production writer uses the serial executor for all isolated pieces.
type Rows = [(u64, [u8; 8]); 3];

fn apply(rows: &Rows, file: &mut [u8]) -> Result<(), ()> {
    let [a, b, c]: [usize; 3] = kani::any();
    kani::assume(a < 3 && b < 3 && c < 3 && a != b && b != c && a != c);
    kani::assume(rows[a].0 <= rows[b].0 && rows[b].0 <= rows[c].0);
    let mut alone = [true; 3];
    let (mut reach, mut furthest) = (0u64, None);
    for i in [a, b, c] {
        let (at, data) = &rows[i];
        extend_sweep!(alone, reach, furthest, i, *at, data.len());
    }
    let (base, length) = (file.as_mut_ptr() as usize, file.len());
    // SAFETY: the source rows and mapped file are distinct, and each
    // invocation completes before the next one.
    let put = |bytes: &[u8], at: u64| unsafe { mapped_write!(base, length, bytes, at, ()) };
    isolated_pieces!(rows, alone).try_for_each(|(at, piece)| put(piece, at))?;
    store_overlaps!(rows, alone, put)
}

#[kani::proof]
#[kani::unwind(12)]
fn the_last_overlapping_word_wins_at_each_file_byte() {
    let rows: Rows = kani::any();
    let [a, b, c] = rows.map(|(at, _)| at);
    kani::assume(a <= 16 && b <= 16 && c <= 16);
    let mut file: [u8; 24] = kani::any();
    let byte: usize = kani::any();
    kani::assume(byte < file.len());
    let expected = rows
        .iter()
        .rev()
        .find_map(|(at, data)| byte.checked_sub(*at as usize).and_then(|i| data.get(i).copied()))
        .unwrap_or(file[byte]);
    let result = apply(&rows, &mut file);
    assert!(result.is_ok());
    assert!(file[byte] == expected);
    kani::cover!(a == c && b >= a + 8 && byte == c as usize && expected != rows[0].1[0], "repeated field");
    kani::cover!(a == 0 && b == 6 && c == 12 && byte == 7, "bridge between disjoint neighbors");
    kani::cover!(a == 16 && b == 8 && c == 0, "three isolated addends in descending order");
    kani::cover!(a == b && b == c && byte == 23 && c == 16, "three writes at the very end");
    kani::cover!(a > 0 && b > 0 && c > 0 && byte == 0, "untouched prefix");
}

// A short mapping can reject an operation after earlier callbacks
// succeeded. One isolated write between two colliding entries moves
// to the first phase. Model the exact visible prefix on each failure.
#[kani::proof]
#[kani::unwind(12)]
fn a_rejected_store_exposes_exactly_the_completed_prefix() {
    let rows: Rows = kani::any();
    let [a, b, c] = rows.map(|(at, _)| at);
    kani::assume(a <= 16 && b <= 16 && c <= 16);
    kani::assume(a.abs_diff(c) < 8 && a.abs_diff(b) >= 8 && b.abs_diff(c) >= 8);
    let mut file: [u8; 24] = kani::any();
    let (len, byte): (usize, usize) = kani::any();
    kani::assume(len <= file.len() && byte < file.len());
    let mut expected = file[byte];
    let mut completed = 0;
    for (at, data) in [rows[1], rows[0], rows[2]] {
        let start = at as usize;
        if start + 8 > len {
            break;
        }
        if (start..start + 8).contains(&byte) {
            expected = data[byte - start];
        }
        completed += 1;
    }
    let changed = expected != file[byte];
    let result = apply(&rows, &mut file[..len]);
    assert!(result.is_ok() == (completed == 3));
    assert!(file[byte] == expected);
    kani::cover!(completed == 0 && a + 8 <= len as u64, "first queued entry fits but must wait");
    kani::cover!(completed == 1 && changed, "isolated write survives rejection of earlier entry");
    kani::cover!(completed == 2 && changed && byte == a as usize, "last overlapping entry refused");
    kani::cover!(completed == 3 && changed && a == c, "two writes to the same addend succeed");
}

// Adjacent swaps of disjoint callbacks generate every serial order of
// the independent pieces. Check their effect through raw copies, with
// arbitrary initial bytes and partial-word tails on either side.
#[kani::proof]
#[kani::unwind(10)]
fn disjoint_mapped_writes_commute_and_preserve_the_gap() {
    let (x, y): ([u8; 8], [u8; 8]) = kani::any();
    let (a, b, m, n, q): (usize, usize, usize, usize, usize) = kani::any();
    kani::assume(a < 24 && b < 24 && m > 0 && m <= 8 && n > 0 && n <= 8 && q < 24);
    kani::assume(a + m <= b && b + n <= 24);
    let before: [u8; 24] = kani::any();
    let perform = |first: (usize, &[u8]), second: (usize, &[u8])| {
        let mut file = before;
        let (base, length) = (file.as_mut_ptr() as usize, file.len());
        // SAFETY: two disjoint ranges of a local file and external sources.
        let put = |bytes: &[u8], at: u64| unsafe { mapped_write!(base, length, bytes, at, ()) };
        assert!(put(first.1, first.0 as u64).is_ok());
        assert!(put(second.1, second.0 as u64).is_ok());
        file[q]
    };
    let (left, right) = ((a, &x[..m]), (b, &y[..n]));
    let f = perform(left, right);
    let r = perform(right, left);
    let expected = if (a..a + m).contains(&q) {
        x[q - a]
    } else if (b..b + n).contains(&q) {
        y[q - b]
    } else {
        before[q]
    };
    assert!(f == expected && r == expected);
    kani::cover!(a + m == b && q == b && f != before[q], "adjacent pieces change boundary byte");
    kani::cover!(m == 8 && n == 8 && a + m < q && q < b, "guard between complete words");
    kani::cover!(n == 1 && b == 23 && q == 23 && r != before[q], "single trailing byte");
}

// Writes::put must never enqueue a zero-length interval. The sweep
// proof uses that invariant for each successive input entry.
#[kani::proof]
#[kani::unwind(10)]
fn queuing_an_addend_preserves_the_earlier_bytes_and_skips_empty_intervals() {
    let (offset, old, value, n): (u64, u64, u64, usize) = kani::any();
    kani::assume(n <= 8);
    let mut writes = super::Writes::default();
    writes.bytes = Vec::with_capacity(2);
    writes.put(offset, old.to_le_bytes().to_vec());
    writes.put(offset, value.to_le_bytes()[..n].to_vec());
    assert!(writes.bytes.len() == 1 + usize::from(n != 0));
    assert!(writes.bytes[0].0 == offset && super::u64_at(&writes.bytes[0].1, 0) == Some(old));
    if n > 0 {
        let (at, row) = &writes.bytes[1];
        assert!(*at == offset && row.len() == n);
        let i: usize = kani::any();
        kani::assume(i < n);
        assert!(row[i] == (value >> (i * 8)) as u8);
        kani::cover!(i == 7 && n == 8 && value != old, "second full write to the same place");
        kani::cover!(n == 1 && offset > u64::from(u32::MAX), "one trailing byte at a large offset");
    }
    kani::cover!(n == 0 && writes.bytes.len() == 1, "empty tail omitted");
}
