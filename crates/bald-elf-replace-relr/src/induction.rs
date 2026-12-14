use super::{Bitmap, Cursor};

// Start empty or after any valid prefix. A direct address may reset the
// cursor backwards. Padding still occupies an entire bitmap window.
#[kani::proof]
fn every_word_advances_or_resets_a_checked_cursor() {
    assert!(Cursor::default().0.is_none());
    let before: Option<u64> = kani::any();
    let mut cursor = Cursor(before);
    let word: u64 = kani::any();
    let direct = word.is_multiple_of(2);
    let base = if direct { Some(word) } else { before };
    let width = if direct { 8 } else { 63 * 8 };
    let end = base.and_then(|addr| u64::try_from(u128::from(addr) + width).ok());
    let window = cursor.read(word.to_le_bytes());
    assert!(window.is_some() == end.is_some());
    if let Some(window) = window {
        assert!(cursor.0 == end);
        assert!(Some(window.base) == base);
        assert!(window.bits == if direct { 1 } else { word / 2 });
    } else {
        assert!(cursor.0 == before);
    }
    kani::cover!(before.is_none() && !direct, "no initial address");
    kani::cover!(before.is_some_and(|n| n > word) && direct && word % 8 == 2, "unaligned backward reset");
    kani::cover!(before.is_some() && direct && end.is_none(), "direct reset overflows");
    kani::cover!(before.is_some() && word == 1 && end.is_none(), "padding crosses the address limit");
    kani::cover!(word == u64::MAX && end == Some(u64::MAX - 1), "last even full window");
}

// 'done' is an arbitrary consumed prefix of slots, including any skipped
// zeroes. At every step the yielded and pending masks partition the word.
// A nonempty suffix decreases strictly. Termination leaves every set bit
// accounted for once, including the singleton of a direct entry.
#[kani::proof]
fn remaining_slots_partition_the_word_until_exhaustion() {
    let base: u64 = kani::any();
    let direct: bool = kani::any();
    let slots = if direct { 1u8 } else { 63 };
    kani::assume(base <= u64::MAX - 8 * u64::from(slots));
    let original = if direct { 1 } else { kani::any::<u64>() >> 1 };
    let done: u8 = kani::any();
    kani::assume(done <= slots);
    let emitted = original & ((1u64 << done) - 1);
    let pending = original ^ emitted;
    let mut window = Bitmap { base, bits: pending };
    let item = window.next();
    assert!(window.base == base);
    if let Some(site) = item {
        assert!(site >= base && (site - base).is_multiple_of(8));
        let slot = (site - base) / 8;
        assert!(slot >= u64::from(done) && slot < u64::from(slots));
        let bit = 1u64 << slot;
        assert!(pending & bit != 0 && emitted & bit == 0);
        let through = (bit - 1) | bit;
        assert!(emitted | bit == original & through);
        assert!(window.bits == original & !through);
        assert!(window.bits < pending);
        kani::cover!(direct && done == 0, "direct singleton");
        kani::cover!(done == 0 && slot == 62, "only highest bit");
        kani::cover!(done == 62 && original == u64::MAX >> 1, "last of all 63 sites");
    } else {
        assert!(emitted == original && window.bits == 0);
        kani::cover!(original == 0 && done == 0, "empty padding");
        kani::cover!(emitted != 0 && done < slots, "trailing zeroes");
    }
}

fn record() -> super::Rela {
    super::Rela { offset: kani::any(), sym: kani::any(), kind: kani::any(), addend: kani::any() }
}

// At an arbitrary query address, a prefix is summarized by membership.
// Starting at false, fold the retained sites first, then the new sites.
// Sorting and deduplication preserve this observation. The unpacked stream
// appends exactly the original record when the packed stream appends none.
#[kani::proof]
fn a_rewrite_preserves_pointwise_membership_and_rela_order() {
    let query: u64 = kani::any();
    let prefix: bool = kani::any();
    let old: u64 = kani::any();
    let gone: bool = kani::any();
    let kept = super::retained(old, &|site| {
        assert_eq!(site, old);
        gone
    });
    let mut present = prefix || kept == Some(query);
    let after_removal = prefix || (old == query && !gone);
    assert!(present == after_removal);

    let relative: u32 = kani::any();
    let new = record();
    let mapped: Option<u64> = kani::any();
    let mut emitted = None;
    let mut carried = None;
    let accepted = super::route(&new, relative, &|site| {
        assert_eq!(site, new.offset);
        mapped
    });
    match accepted {
        Some(super::Route::Packed { at, record }) => {
            emitted = Some((at, *record));
            present |= record.offset == query;
        }
        Some(super::Route::Unpacked(record)) => carried = Some(*record),
        None => {}
    }
    let eligible = new.offset.is_multiple_of(2) && (new.kind, new.sym) == (relative, 0);
    assert!(accepted.is_some() == (!eligible || mapped.is_some()));
    assert!(carried == (!eligible).then_some(new));
    assert!(emitted == mapped.filter(|_| eligible).map(|at| (at, new)));
    assert!(present == (after_removal || (eligible && mapped.is_some() && new.offset == query)));
    kani::cover!(!prefix && old == query && gone && new.offset == query && present, "remove and reinsert");
    kani::cover!(prefix && new.offset == query && emitted.is_some(), "duplicate site");
    kani::cover!(kept == Some(query) && carried.is_some() && new.sym != 0, "old site plus unpacked symbol");
    kani::cover!(new.offset % 2 == 1 && new.kind == relative && new.sym == 0, "odd site remains in RELA");
    kani::cover!(accepted.is_none() && new.offset == query, "no file location");
}

// Without a table, the only relevant prefix fact is whether any record
// already required packing. Iterator::any composes this fact by OR.
#[kani::proof]
#[kani::unwind(3)]
fn a_missing_table_refuses_the_first_packable_record() {
    let asked: bool = kani::any();
    let relative: u32 = kani::any();
    assert!(super::without_table(asked, &[], relative).is_some());
    let new = [record()];
    let prior_packable: bool = kani::any();
    let blocked = asked && prior_packable;
    let remaining = super::without_table(asked, &new, relative);
    let eligible = new[0].offset.is_multiple_of(2) && (new[0].kind, new[0].sym) == (relative, 0);
    // Exercise the production scan across a record boundary as well as the one-record step.
    let pair = [record(), record()];
    let fits = |i: usize| pair[i].offset.is_multiple_of(2) && (pair[i].kind, pair[i].sym) == (relative, 0);
    let scanned = super::without_table(asked, &pair, relative);
    assert!(scanned.is_none() == (asked && (fits(0) || fits(1))));
    if let Some(records) = scanned {
        assert_eq!(records.len(), 2);
        assert!(records[0] == pair[0] && records[1] == pair[1]);
    }
    kani::cover!(asked && !fits(0) && fits(1) && scanned.is_none(), "only the second record needs packing");
    let needs_table = asked && (prior_packable || eligible);
    assert!((blocked || remaining.is_none()) == needs_table);
    if let Some(records) = remaining {
        assert_eq!(records.len(), 1);
        assert!(records[0] == new[0]);
    }
    kani::cover!(asked && !prior_packable && eligible && remaining.is_none(), "first packable site");
    kani::cover!(asked && !prior_packable && !eligible && remaining.is_some(), "only unpacked sites");
    kani::cover!(!asked && eligible && remaining.is_some(), "packing disabled");
    kani::cover!(blocked && !eligible, "earlier packable site still blocks patch");
}
