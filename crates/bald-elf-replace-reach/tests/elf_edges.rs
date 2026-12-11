#![cfg(kani)]
use bald_elf_replace_elf::{Rela, Symbol};
use bald_elf_replace_reach::input::edge;
use bald_gc_edges::walk::{bounded::Three, walk};

/// File 0 owns sections A and B. File 1 owns C. Each has up to two
/// relocation edges. Local symbols resolve within the originating file,
/// globals to the selected definition, and unresolved weak references to zero.
#[kani::proof]
#[kani::unwind(6)]
fn elf_relocation_rows_determine_live_sections() {
    let rows: [[u8; 2]; 3] = kani::any();
    let roots = kani::any::<u8>() & 7;
    let short: [bool; 3] = kani::any();
    let weak: bool = kani::any();
    let mut marked = 0u8;
    let result = walk::<_, Three>(
        (0..3).filter(|i| roots & (1 << i) != 0),
        |i| {
            let old = marked;
            marked |= 1 << i;
            old != marked
        },
        |i, ask| {
            let mut table = [0u8; 48];
            for (slot, tag) in rows[i].iter().copied().enumerate() {
                // ELF64_R_INFO contains the relocation type in the low
                // word and the symbol index in the high word.
                let at = slot * 24;
                table[at + 8] = if tag & 4 != 0 { 127 } else { [1, 2, 4, 1][usize::from(tag & 3)] };
                table[at + 12] = (tag & 3) + 1;
            }
            let local_section = if i == 0 { 2 } else { 1 };
            let symbols = [
                Symbol::default(),
                Symbol { shndx: local_section, ..Symbol::default() },
                Symbol { info: 0x10, ..Symbol::default() },
                Symbol { info: 0x20, ..Symbol::default() },
            ];
            let local = |section| Some(if i == 2 { 2 } else { section - 1 });
            let global = |index| match index {
                2 => Some((i + 1) % 3),
                3 if weak => Some(0),
                _ => None,
            };
            Rela::visit(&table[..48 - usize::from(short[i])], |r| edge(r, &symbols, local, global, ask))
        },
    );
    // Independent specification on the logical input, enumerating all
    // simple paths. An invalid row anywhere reachable prevents admission.
    let mut graph = [0u8; 3];
    let mut invalid = 0;
    for i in 0..3 {
        if short[i] {
            invalid |= 1 << i;
        }
        for tag in rows[i] {
            if tag & 4 != 0 || tag & 3 == 3 {
                invalid |= 1 << i;
            } else {
                graph[i] |= match tag & 3 {
                    0 => [2, 1, 4][i],
                    1 => [2, 4, 1][i],
                    _ => u8::from(weak),
                };
            }
        }
    }
    let mut fresh = roots;
    for i in 0..3 {
        if roots & (1 << i) != 0 {
            fresh |= graph[i];
            for (j, out) in graph.iter().enumerate() {
                if graph[i] & (1 << j) != 0 {
                    fresh |= out;
                }
            }
        }
    }
    assert!(result.is_some() == (fresh & invalid == 0));
    if result.is_some() {
        assert!(marked == fresh);
    }
    kani::cover!(result.is_some() && marked == 7 && roots == 1, "one root reaches all three sections");
    kani::cover!(result.is_none() && roots == 1 && short[1] && !short[0], "reachable truncated relocation table");
    kani::cover!(result.is_some() && short[2] && marked == 3, "unreachable malformed table leaves live closure intact");
}
