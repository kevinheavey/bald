use super::{SortedIndex, Symbols, matching, name_hash, visit_globals};
use bald_elf_replace_elf::{RELA_SIZE, Rela, SYMBOL_SIZE};

// The ELF parser's platform-dispatched memchr is a trusted primitive.
#[allow(dead_code, reason = "called through kani::stub")]
fn terminated(table: &[u8], at: u32) -> Option<&[u8]> {
    let tail = table.get(at as usize..)?;
    Some(&tail[..tail.iter().position(|&b| b == 0)?])
}

#[allow(dead_code, reason = "called through kani::stub")]
fn collision(_: &[u8]) -> u64 {
    7
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(bald_elf_replace_elf::string, terminated)]
#[kani::stub(super::name_hash, collision)]
fn recorded_reference_is_in_the_global_index() {
    let names = b"\0a\0b\0";
    let mut rows = [0; 2 * SYMBOL_SIZE];
    // Two ELF64 symbol records in either name order, with arbitrary bindings and sections.
    let swapped: bool = kani::any();
    rows[0] = if swapped { 3 } else { 1 };
    rows[SYMBOL_SIZE] = if swapped { 1 } else { 3 };
    for i in [0, SYMBOL_SIZE] {
        rows[i + 4] = kani::any();
        rows[i + 6..i + 8].copy_from_slice(&kani::any::<[u8; 2]>());
    }
    let mut site = [0; RELA_SIZE];
    site[12] = u8::from(kani::any::<bool>());
    let record = Rela::read(&site, 0).unwrap();
    let first = usize::from(kani::any::<bool>());
    kani::assume(first <= record.sym as usize);
    let at = record.sym as usize * SYMBOL_SIZE;
    kani::assume(rows[at + 4] >> 4 != 0);
    let expected = if (record.sym == 1) ^ swapped { b"b" } else { b"a" }.as_slice();
    let table = Symbols { symtab: &rows, strtab: names, first_global: first, archive: false };
    let mut found = None;
    visit_globals(&table, |g| {
        if g.symbol == record.sym {
            assert!(found.replace(g).is_none());
        }
    })
    .unwrap();
    let g = found.unwrap();
    assert_eq!(g.hash, name_hash(expected));
    assert_eq!(g.name(&rows, names), Some(expected));
    assert_eq!(g.defined, rows[at + 6..at + 8] != [0, 0]);
    assert_eq!(g.weak, rows[at + 4] >> 4 == 2);
    kani::cover!(record.sym == 1 && g.weak && !g.defined, "undefined weak user");
}

#[kani::proof]
#[kani::unwind(8)]
fn sorted_hash_lookup_preserves_each_collision() {
    let hashes: [u64; 4] = kani::any();
    let query: u64 = kani::any();
    kani::assume(hashes.windows(2).all(|w| w[0] <= w[1]));
    let index = std::array::from_fn::<_, 4, _>(|i| super::key(hashes[i], i as u32, (3 - i) as u32));
    let index = SortedIndex(index);
    let mut matches = matching(&index, query);
    for (i, hash) in hashes.into_iter().enumerate() {
        if hash == query {
            assert_eq!(matches.next(), Some((i, 3 - i)));
        }
    }
    assert_eq!(matches.next(), None);
    kani::cover!(hashes[0] == query && hashes[3] == query, "four colliding global records");
}

/// The bytes an unchanged object's direct call and stored pointer expose after
/// a four-byte entry moves. Use an unrelated name in the same hash bucket too.
#[cfg(test)]
#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(bald_elf_replace_elf::string, terminated)]
#[kani::stub(super::name_hash, collision)]
fn moved_entry_through_symbol_lookup_to_caller_bytes() {
    use bald_elf_replace_copies::entry::Pinned;
    use bald_elf_replace_reloc::{Context, Target, apply};
    use bald_elf_types::{R_X86_64_64, R_X86_64_PLT32};

    let base = kani::any::<u64>() & !0xffff;
    let addr = || base + u64::from(kani::any::<u16>());
    let old = Pinned {
        address: addr(),
        room: 4,
        function: true,
        size: 4,
        weak: kani::any(),
        visibility: Some(0),
        shared: false,
    };
    let body = addr();
    kani::assume(body != old.address);
    let entry = Pinned::publish(Some(&old), || None, true, false, (body, 128));
    let refers: bool = kani::any();
    let other = addr();
    let initial = if refers { old.address } else { other };
    let mut call = [0xe8, 0, 0, 0, 0];
    call[1..].copy_from_slice(&(initial.wrapping_sub(base + 5) as i32).to_le_bytes());
    let mut pointer = initial.to_le_bytes();

    let names = b"\0f\0g\0";
    let mut row = [0; SYMBOL_SIZE];
    row[0] = if refers { 1 } else { 3 };
    row[4] = if kani::any() { 0x10 } else { 0x20 };
    let table = Symbols { symtab: &row, strtab: names, first_global: 0, archive: false };
    let mut global = None;
    visit_globals(&table, |g| global = Some(g)).unwrap();
    let g = global.unwrap();
    // With one row the sorted index is its singleton. Actual name recovery
    // uses the symbol index in the ELF64 Rela, independent of its hash.
    let mut raw = [0; RELA_SIZE];
    raw[0] = 1;
    raw[8] = R_X86_64_PLT32 as u8;
    raw[16..].copy_from_slice(&(-4i64).to_le_bytes());
    let r = Rela::read(&raw, 0).unwrap();
    let index = SortedIndex([super::key(g.hash, 0, 0)]);
    let globals = [[g]];
    let mut repaired = false;
    if entry.retired.is_some() {
        for (table, at) in matching(&index, name_hash(b"f")) {
            let g = globals[table][at];
            if g.symbol == r.sym && g.name(&row, names) == Some(b"f") {
                let target = Target { address: entry.address, ..Target::default() };
                let ctx = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
                assert!(matches!(apply(&mut call, base, true, (r.kind, r.offset, r.addend), &target, &ctx), Ok(None)));
                assert!(matches!(apply(&mut pointer, base, false, (R_X86_64_64, 0, 0), &target, &ctx), Ok(None)));
                repaired = true;
            }
        }
    }
    let destination = if refers { body } else { other };
    let disp = i32::from_le_bytes(call[1..].try_into().unwrap());
    assert_eq!(call[0], 0xe8);
    assert_eq!((base + 5).wrapping_add_signed(i64::from(disp)), destination);
    assert_eq!(u64::from_le_bytes(pointer), destination);
    assert_eq!(repaired, refers);
    kani::cover!(refers && repaired, "both unchanged fields reach moved body");
    kani::cover!(!refers && !repaired, "unrelated hash collision retains both fields");
}

#[kani::proof]
#[kani::unwind(4)]
fn index_keys_preserve_tuple_order_and_both_ordinals() {
    let a: (u64, u32, u32) = kani::any();
    let b: (u64, u32, u32) = kani::any();
    let first = super::key(a.0, a.1, a.2);
    let second = super::key(b.0, b.1, b.2);
    assert_eq!(first < second, a < b);
    assert_eq!(first == second, a == b);
    let index = SortedIndex([first]);
    assert_eq!(matching(&index, a.0).next(), Some((a.1 as usize, a.2 as usize)));
}
