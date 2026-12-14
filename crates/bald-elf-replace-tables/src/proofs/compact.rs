//! Observe the same extent checks and relative record transfers as the
//! sparse writer, independently of allocation and parallel collection.
use bald_elf_replace_elf::{RELA_SIZE as SIZE, Rela};
use bald_elf_replace_spans::cursor::Area;

const BASE: u64 = 0x1_0000_0101;

fn extent(data: &[u8], area: Area, tagged: (u64, u64), count: Option<u64>) -> Option<(usize, usize)> {
    table_extent!(data, area, tagged, count, table, total, split);
    Some((total, split))
}

#[kani::proof]
fn in_place_requires_matching_addresses_sizes_and_a_valid_count() {
    let (address, size, count): (u64, u64, Option<u64>) = kani::any();
    let area = Area::new(BASE, 1, 72, 96).unwrap();
    let available = kani::any_where(|n: &usize| *n <= 97);
    let bytes = [0u8; 97];
    let updated = extent(&bytes[..available], area, (address, size), count);
    let valid = address == BASE && size == 72 && available >= 73 && count.is_some_and(|n| n <= 3);
    assert!(updated.is_some() == valid);
    if let Some((total, split)) = updated {
        assert!(total == 3 && Some(split as u64) == count);
    }
    kani::cover!(valid && count == Some(3) && available == 73, "relative-only exact fit");
    kani::cover!(address == BASE as u32 as u64 && size == 72 && count == Some(0) && available == 97, "high bits");
    kani::cover!(address == BASE && size == 96 && count == Some(0) && available == 97, "capacity is not usage");
    kani::cover!(address == BASE && size == 72 && count == Some(4) && available == 73, "impossible prefix");
    kani::cover!(address == BASE && size == 72 && count == None && available == 73, "missing count");
}

#[kani::proof]
fn count_guard_constrains_only_the_nonrelative_suffix() {
    let data = [0u8; SIZE * 4098];
    let n = kani::any_where(|n: &u64| *n <= 4098);
    let area = Area::new(BASE, 0, 24 * n, 24 * 4098).unwrap();
    let count: u64 = kani::any();
    let result = extent(&data, area, (BASE, n * 24), Some(count));
    let allowed = count <= n && count >= n.saturating_sub(4096);
    assert!(result.is_some() == allowed);
    kani::cover!(n == 4098 && count == 2, "exactly 4096 other rows");
    kani::cover!(n == 4098 && count == 1, "one other row too many");
    kani::cover!(n == 4098 && count == n, "large all-relative prefix");
}

fn row(i: u64) -> Rela {
    Rela { kind: 8, sym: 0, offset: 0x1011 + 8 * i, addend: kani::any() }
}

#[derive(Default)]
struct Writes {
    rows: [Rela; 6],
    touched: u8,
}

fn rewrite<const N: usize, const M: usize>(
    old: [Rela; N],
    holes: &[usize],
    coming: [Rela; M],
) -> Option<(usize, Writes)> {
    let split = N;
    let mut writes = Writes::default();
    for i in 0..N {
        writes.rows[i] = old[i];
    }
    let record = |i: usize| old.get(i).copied();
    fill_relatives!(
        split,
        holes,
        coming,
        record,
        |slot: usize, row: &Rela| {
            assert!(writes.touched & (1 << slot) == 0);
            writes.touched |= 1 << slot;
            writes.rows[slot] = Rela::read(&row.encode(), 0).unwrap();
        },
        relatives
    );
    Some((relatives, writes))
}

#[kani::proof]
#[kani::unwind(5)]
fn relative_append_admits_exactly_the_complete_byte_extent() {
    let room: u64 = kani::any();
    kani::assume((24..=72).contains(&room));
    let area = Area::new(BASE, 1, 24, room).unwrap();
    let new = [row(1), row(2)];
    let (prefix, writes) = rewrite([row(0)], &[], [new[0], new[1]]).unwrap();
    let updated = area.with_used((prefix * SIZE) as u64);
    assert!(updated.is_some() == (room == 72));
    if let Some(area) = updated {
        assert!(area.used() == 72 && prefix == 3);
        assert!(writes.touched == 6);
        assert!(writes.rows[1] == new[0] && writes.rows[2] == new[1]);
    }
    kani::cover!(room == 71 && writes.touched == 6, "both appends staged for discard");
    kani::cover!(room == 24 && updated.is_none(), "no spare room");
    kani::cover!(room == 72 && new[0].addend < 0 && new[1].addend > 0, "exact fit with signed rows");
}

// The mover can only select whole records. Track distinct input
// ordinals in place of payloads to prove origin, uniqueness and order.
fn transfer<const M: usize>(split: usize, holes: &[usize], coming: [u8; M]) -> Option<(usize, [u8; 5], u8)> {
    let mut slots = [0u8, 1, 2, 3, 4];
    let mut touched = 0u8;
    let record = |i: usize| (i < split).then_some(i as u8);
    fill_relatives!(
        split,
        holes,
        coming,
        record,
        |slot: usize, id: &u8| {
            assert!(touched & (1 << slot) == 0);
            touched |= 1 << slot;
            slots[slot] = *id;
        },
        relatives
    );
    Some((relatives, slots, touched))
}

// Remove an arbitrary subset of a relative run. Refill its first
// vacancy, if any, then close holes by moving surviving suffix rows.
// Compare multiplicities, not the physical order of relative records.
#[kani::proof]
#[kani::unwind(5)]
fn holes_and_append_leave_one_copy_of_each_surviving_relative() {
    let removed = kani::any::<u8>() & 7;
    let mut holes = [0; 3];
    let mut n = 0;
    for i in 0..3 {
        if removed & (1 << i) != 0 {
            holes[n] = i;
            n += 1;
        }
    }
    let (size, slots, touched) = transfer(3, &holes[..n], [3]).unwrap();
    let expected = 4 - removed.count_ones() as usize;
    assert!(size == expected);
    let mut seen = 0u8;
    for &i in &slots[..size] {
        assert!(i <= 3);
        assert!(seen & (1 << i) == 0);
        seen |= 1 << i;
    }
    assert!(seen == (15 ^ removed));
    kani::cover!(removed == 0 && touched == 8, "all retained then grow");
    kani::cover!(removed == 3 && touched == 3, "reuse one hole and backfill another");
    kani::cover!(removed == 7 && size == 1, "entire prefix replaced by one row");
    kani::cover!(removed == 4 && size == 3, "last slot replaced in place");
}

#[kani::proof]
#[kani::unwind(5)]
fn the_tail_donor_skips_removed_rows_even_at_the_old_end() {
    let dropped = kani::any_where(|i: &u8| (2..=4).contains(i));
    let (size, slots, touched) = transfer(5, &[0, 1, dropped as usize], []).unwrap();
    assert!(size == 2 && touched == 3);
    let first = if dropped == 4 { 3 } else { 4 };
    let second = if dropped == 2 { 3 } else { 2 };
    assert!(slots[0] == first && slots[1] == second);
    kani::cover!(dropped == 2, "both donors precede the tail hole in reverse order");
    kani::cover!(dropped == 3, "a hole between donors");
    kani::cover!(dropped == 4, "the end is a hole");
}
