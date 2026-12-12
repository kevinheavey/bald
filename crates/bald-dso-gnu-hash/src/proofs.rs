use super::{Bloom, GnuHash, Lookup, STB_WEAK, Sym, VERSYM_HIDDEN};
use bald_elf_types::STB_GLOBAL;

// The GNU hashes of "A" and "B" differ only in their low bit. The chain
// repurposes that bit for termination, so only name comparison distinguishes
// them. Arbitrary strengths and hidden versions compete within the prefix.
#[kani::proof]
#[kani::unwind(7)]
fn visible_chain_prefers_first_strong_then_first_weak() {
    let same: [bool; 3] = kani::any();
    let weak: [bool; 3] = kani::any();
    let hidden: [bool; 3] = kani::any();
    let count = kani::any_where(|n: &usize| (1..=3).contains(n));
    let hash = bald_elf_hash::gnu_hash(b"A");
    assert!(hash ^ bald_elf_hash::gnu_hash(b"B") == 1);
    let symbol = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_size: 0, st_value: 0 };
    let mut syms = [symbol; 4];
    let mut versions = [0; 4];
    let mut chains = [hash & !1; 3];
    for i in 0..3 {
        syms[i + 1] = Sym {
            st_name: if same[i] { 1 } else { 3 },
            st_info: (if weak[i] { STB_WEAK } else { STB_GLOBAL }) << 4,
            st_shndx: 1,
            ..symbol
        };
        versions[i + 1] = if hidden[i] { 2 | VERSYM_HIDDEN } else { 2 };
        if i + 1 == count || i == 2 {
            chains[i] |= 1;
        }
    }
    let table = GnuHash { symoffset: 1, shift: 5, bloom: Bloom::Wide(&[u64::MAX]), buckets: &[1], chains: &chains };
    let lookup = Lookup::new(&syms, b"\0A\0B\0", Some(&versions), &[], 1, 0, Some(table));
    assert!(lookup.hashed());
    let visible = |i: &usize| same[*i] && !hidden[*i];
    let strong = (0..count).find(|i| visible(i) && !weak[*i]);
    let expected = strong.or_else(|| (0..count).find(visible)).map(|i| i + 1);
    let found = lookup.find_hashed(b"A", hash);
    assert!(found == expected);
    kani::cover!(
        found == Some(3) && same[0] && !hidden[0] && weak[0] && !same[1] && !weak[2],
        "collision before strong"
    );
    kani::cover!(found == Some(1) && weak[0] && count == 3 && same[1] && hidden[1] && !weak[1], "hidden strong");
    kani::cover!(found.is_none() && count == 1 && same[1] && !hidden[1], "early end");
}
