//! Project the actual ELF64 RELA row and queued addend onto a byte of
//! the watched application word. The ranks, last value and rejection
//! flag are the same ones carried through the stream and publication.
use super::{Attempt, MAX_SITES, Published, Rela, Stream};
use bald_elf_replace_elf::RELA_SIZE;

fn collecting(query: u64, room: usize) -> (Published, Attempt) {
    let old: Published = kani::any();
    kani::assume(old.agrees(query));
    let mut a: Attempt = kani::any();
    a.full = false;
    a.reserved = 0;
    a.wire = Stream::default();
    kani::assume(a.agrees::<8>(old, query, false) && a.inputs.len <= MAX_SITES - room);
    (old, a)
}

#[kani::proof]
#[kani::stub(std::vec::Vec::push, super::reserved_push)]
#[kani::unwind(10)]
fn a_rela_row_updates_exactly_the_mapped_addend_bytes() {
    let (query, kind): (u64, u32) = kani::any();
    let (old, mut a) = collecting(query, 1);
    let previous = a.addend;
    let had_site = a.expected.live;
    let failed = a.failed;
    let count = a.inputs.len;

    // Include unaligned rows and incomplete final records. Decode the
    // reference fields directly from the four ELF little-endian lanes.
    let data: [u8; RELA_SIZE + 1] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= RELA_SIZE);
    let row = Rela::read(&data[..1 + length], 1);
    assert!(row.is_some() == (length == RELA_SIZE));
    let Some(record) = row else {
        kani::cover!(length == RELA_SIZE - 1 && count > 65535, "incomplete late row");
        return;
    };
    let address = u64::from_le_bytes(data[1..9].try_into().unwrap());
    let code = u32::from_le_bytes(data[9..13].try_into().unwrap());
    let symbol = u32::from_le_bytes(data[13..17].try_into().unwrap());
    let value = u64::from_le_bytes(data[17..25].try_into().unwrap());
    let pack = code == kind && symbol == 0 && address & 1 == 0;

    // A fixed mapping for the query. Distinct application words have
    // disjoint file ranges. An absent mapping must poison the attempt.
    let (file, lane, dest): (u64, u64, Option<u64>) = kani::any();
    kani::assume(file <= u64::MAX - 8 && lane < 8);
    if let Some(at) = dest {
        kani::assume(at <= u64::MAX - 8);
        kani::assume(if address == query { at == file } else { at + 8 <= file || file + 8 <= at });
    }
    let mut byte = (previous >> (8 * lane)) as u8;
    let routed = a.patch(query, kind, record, dest);
    assert!(routed.is_err() == (pack && dest.is_none()));
    assert!(matches!(routed, Ok(None)) == !pack);
    if let Ok(Some((site, bytes))) = routed {
        let at = dest.unwrap();
        assert!(site == address);
        // Observe by file position only. The production append helper
        // checks that the queue retained the exact mapped offset.
        let index = (file + lane).wrapping_sub(at);
        if index < 8 {
            byte = bytes[index as usize];
        }
    } else if !pack {
        let other = record.encode();
        let i: usize = kani::any();
        kani::assume(i < RELA_SIZE);
        assert!(other[i] == data[1 + i]);
    }
    let mapped = pack && dest.is_some();
    let replace = mapped && address == query;
    assert!(a.inputs.len == count + usize::from(mapped));
    assert!(a.failed == (failed || (pack && dest.is_none())));
    assert!(a.expected.live == (had_site || replace));
    assert!(a.addend == if replace { value } else { previous });
    assert!(byte == (a.addend >> (8 * lane)) as u8);
    assert!(a.agrees::<8>(old, query, false));
    kani::cover!(replace && had_site && previous != value && lane == 7 && byte == 255, "overwrite sign byte");
    kani::cover!(!pack && code == kind && symbol != 0 && address == query, "symbolic residual at same site");
    kani::cover!(mapped && dest == Some(file + 8) && count > 65535, "next field after long prefix");
    kani::cover!(!failed && a.failed && had_site && address != query, "unmapped unrelated relocation");
    kani::cover!(replace && !had_site && !a.failed && file % 8 != 0, "new unaligned mapping");
}

// Suffixes and publication need only one difference between the two
// attempts: the value of the application word. The sort input ranks,
// presence, and the poisoned bit must match even for a rejected edit.
#[derive(Clone, Copy)]
struct Update {
    row: Rela,
    destination: Option<u64>,
}

impl Update {
    fn any() -> Self {
        Self {
            row: Rela { offset: kani::any(), kind: kani::any(), sym: kani::any(), addend: kani::any() },
            destination: kani::any(),
        }
    }

    fn writes(self, query: u64, kind: u32) -> bool {
        query & 1 == 0
            && self.row.offset == query
            && self.row.sym == 0
            && self.row.kind == kind
            && self.destination.is_some()
    }

    fn apply(self, a: &mut Attempt, query: u64, kind: u32) {
        let _ = a.patch(query, kind, self.row, self.destination);
    }
}

fn same_sites(a: &Attempt, b: &Attempt, old: Published, query: u64) {
    assert!(a.inputs == b.inputs && a.expected.live == b.expected.live && a.failed == b.failed);
    assert!(a.agrees::<8>(old, query, false) && b.agrees::<8>(old, query, false));
}

// Any adjacent exchange at an arbitrary cut of an incremental edit.
// A different order can affect the packed loader only when both rows
// write distinct values to the very same live site. The order of
// unpacked records is deliberately outside this equivalence.
#[kani::proof]
#[kani::stub(std::vec::Vec::push, super::reserved_push)]
#[kani::unwind(10)]
fn exchanging_rela_rows_changes_only_a_colliding_addend() {
    let (query, kind): (u64, u32) = kani::any();
    let (old, mut left) = collecting(query, 2);
    let mut right = Attempt { wire: Stream::default(), ..left };
    let (a, b) = (Update::any(), Update::any());
    kani::assume(a.row.offset != b.row.offset || a.destination == b.destination);
    a.apply(&mut left, query, kind);
    b.apply(&mut left, query, kind);
    b.apply(&mut right, query, kind);
    a.apply(&mut right, query, kind);
    let collision = a.writes(query, kind) && b.writes(query, kind) && a.row.addend != b.row.addend;
    let changed = left.addend != right.addend;
    assert!(changed == collision);
    if changed {
        assert!(left.addend == b.row.addend as u64 && right.addend == a.row.addend as u64);
    }
    same_sites(&left, &right, old, query);
    kani::cover!(changed && !left.failed && left.inputs.len > 65535, "late duplicate with last write wins");
    kani::cover!(changed && left.failed, "poisoned attempt still has a staged difference");
    kani::cover!(!changed && a.writes(query, kind) && b.writes(query, kind), "identical duplicates");
    kani::cover!(a.writes(query, kind) && b.row.offset == query && b.row.sym != 0, "same address residual");
    kani::cover!(a.writes(query, kind) && b.writes(b.row.offset, kind) && b.row.offset != query, "two sites");
}

// Induction over every subsequent row. Once the staged difference has
// disappeared an identical suffix cannot recreate it. Stream operations
// depend on the common ranks, never on either addend.
#[kani::proof]
#[kani::stub(std::vec::Vec::push, super::reserved_push)]
#[kani::unwind(10)]
fn a_common_suffix_erases_the_difference_at_its_first_matching_write() {
    let (query, kind): (u64, u32) = kani::any();
    let (old, mut left) = collecting(query, 1);
    let mut right = Attempt { wire: Stream::default(), ..left };
    right.addend = kani::any();
    right.expected.value = right.addend;
    let different = left.addend != right.addend;
    kani::assume(!different || left.expected.live);
    let update = Update::any();
    update.apply(&mut left, query, kind);
    update.apply(&mut right, query, kind);
    let remains = left.addend != right.addend;
    assert!(remains == (different && !update.writes(query, kind)));
    same_sites(&left, &right, old, query);
    kani::cover!(different && !remains && !left.failed, "common overwrite");
    kani::cover!(remains && update.row.offset == query && update.row.sym != 0, "residual is no overwrite");
    kani::cover!(remains && update.writes(update.row.offset, kind) && !left.failed, "distinct mapped update");
    kani::cover!(!remains && !different && left.failed, "no revival after refusal");
}

// Once the sorted sites have been encoded, a common table is ready
// for either staged value. Check the exact condition for an observable
// order dependency through capacity, rollback and modular load bias.
#[kani::proof]
fn only_a_published_patch_exposes_a_staged_difference() {
    let (query, capacity, bias): (u64, u64, u64) = kani::any();
    let old: Published = kani::any();
    let a: Attempt = kani::any();
    kani::assume(old.agrees(query) && !a.full && a.wire.sealed == 1);
    kani::assume(a.agrees::<8>(old, query, false));
    let first = super::Physical { visits: a.wire.visits, value: a.addend, rejected: a.wire.rejected };
    let second = super::Physical { value: kani::any(), ..first };
    let different = first.value != second.value;
    kani::assume(!different || a.expected.live);
    let (left, _) = a.select_patch::<8>(first, capacity);
    let (right, _) = a.select_patch::<8>(second, capacity);
    let ready = !a.blocked && (a.wire.words as u128) * 8 <= u128::from(capacity);
    assert!(left.is_some() == ready && right.is_some() == ready);
    let x = left.unwrap_or(old.image);
    let y = right.unwrap_or(old.image);
    assert!(x.visits == y.visits && x.rejected == y.rejected);
    assert!(ready || (x == old.image && y == old.image));
    let load = |p: super::Physical| p.value.wrapping_add(bias.wrapping_mul(u64::from(p.visits)));
    let exposed = load(x) != load(y);
    assert!(exposed == (different && ready));
    if exposed {
        assert!(x.visits == 1 && load(x).wrapping_sub(load(y)) == first.value.wrapping_sub(second.value));
    }
    let need = a.wire.words as u64 * 8;
    kani::cover!(exposed && capacity == need && load(x) < x.value, "exact fit with wrapped load");
    kani::cover!(different && !a.failed && capacity.checked_add(1) == Some(need), "one byte short");
    kani::cover!(different && old.image.rejected == 1 && capacity >= need, "unreadable prior table");
    kani::cover!(different && old.image.rejected == 0 && a.failed && capacity >= need, "mapping failure");
    kani::cover!(exposed && a.wire.rejected == 1, "visible now but unreadable on next edit");
}
