use super::{Symbols, matching, name_hash, visit_globals};
use bald_elf_replace_elf::{RELA_SIZE, Rela, SYMBOL_SIZE};

// The ELF parser's platform-dispatched memchr is a trusted primitive.
fn terminated(table: &[u8], at: u32) -> Option<&[u8]> {
    let tail = table.get(at as usize..)?;
    Some(&tail[..tail.iter().position(|&b| b == 0)?])
}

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
    let index = std::array::from_fn::<_, 4, _>(|i| (hashes[i], i as u32, (3 - i) as u32));
    let mut matches = matching(&index, query);
    for (i, hash) in hashes.into_iter().enumerate() {
        if hash == query {
            assert_eq!(matches.next(), Some((i, 3 - i)));
        }
    }
    assert_eq!(matches.next(), None);
    kani::cover!(hashes[0] == query && hashes[3] == query, "four colliding global records");
}
