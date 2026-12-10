#![cfg(kani)]

use bald_elf_replace_elf::{Rela, Symbol};
use bald_elf_replace_moves::population::selection::membership::weak_change;
use bald_elf_replace_plan::WeakBinding;
use bald_elf_replace_reach::{
    archive::{SelectedOwner, select},
    input::{External, edge, external},
};
use bald_elf_replace_reloc::{Context, Target, apply};
use bald_gc_edges::walk::{bounded::Three, walk};

// Ordinary one-byte names at the two ELF string-table offsets. The
// native string search uses CPU dispatch, outside this bounded harness.
fn name(symbol: Symbol) -> &'static [u8] {
    match symbol.name {
        1 => b"a",
        3 => b"b",
        _ => panic!("unknown string offset"),
    }
}
fn slot(s: Symbol) -> usize {
    match name(s) {
        b"a" => 0,
        b"b" => 1,
        _ => unreachable!(),
    }
}

fn symbol(offset: u8, info: u8, section: u8) -> Symbol {
    let mut raw = [0; 24];
    raw[0] = offset;
    raw[4] = info;
    raw[6] = section;
    Symbol::read(&raw, 0).unwrap()
}

fn relocation(index: u8, addend: i64) -> [u8; 24] {
    let mut raw = [0; 24];
    raw[0] = 1;
    raw[8] = 1; // R_X86_64_64
    raw[12] = index;
    raw[16..].copy_from_slice(&addend.to_le_bytes());
    raw
}

/// The real state trailer, with a fixed byte sink and two one-byte member keys.
fn saved_members(selected: [bool; 2]) -> ([u8; 26], usize) {
    let keys: [&[u8]; 2] = if selected[0] { [b"m", b"n"] } else { [b"n", b""] };
    let count = usize::from(selected[0]) + usize::from(selected[1]);
    let mut bytes = [0; 26];
    let mut at = 0;
    bald_elf_replace_state::write_members(Some(&keys[..count]), |part| {
        match part {
            [key] => bytes[at] = *key,
            [a, b, c, d, e, f, g, h] => bytes[at..at + 8].copy_from_slice(&[*a, *b, *c, *d, *e, *f, *g, *h]),
            _ => unreachable!(),
        }
        at += part.len();
    });
    (bytes, at)
}

fn loaded_members(bytes: &[u8]) -> [bool; 2] {
    let mut seen = [false; 2];
    let known = bald_elf_replace_state::read_members(bytes, |key| {
        let i = match key {
            b"m" => 0,
            b"n" => 1,
            _ => return None,
        };
        (!std::mem::replace(&mut seen[i], true)).then_some(())
    });
    assert_eq!(known, Some(true));
    seen
}

/// One induction step for a direct owner and two regular archive members.
/// A strong request can occur only in dead code. The unchanged, live weak
/// observer can therefore keep a selected member's section alive on its own.
fn check_archive_edit(direct_a: bool, direct_b: bool) {
    let demand = [direct_a, direct_b, kani::any(), kani::any()]; // direct -> A/B, A -> B, B -> A
    let used: [bool; 4] = kani::any(); // which strong references are in live code
    let observe_b: bool = kani::any();
    let offsets = [1, 3];
    let observation = 1 + usize::from(observe_b);
    let observed = symbol(offsets[observation - 1], 0x20, 0);
    // ELF index zero is STN_UNDEF. Optional unused undefined symbols are
    // weak, so every other row can be global and follow the local prefix.
    let mut tables = [[Symbol::default(), symbol(1, 0x20, 0), symbol(3, 0x20, 0), observed]; 3];
    let owners = [0, 0, 1, 2];
    let destinations = [1, 2, 2, 1];
    for (i, &offset) in offsets.iter().enumerate() {
        tables[i + 1][i + 1] = symbol(offset, 0x12, 1);
    }
    for (k, &needed) in demand.iter().enumerate() {
        if needed {
            let target = destinations[k];
            tables[owners[k]][target] = symbol(offsets[target - 1], 0x10, 0);
        }
    }
    // This bounded dictionary has the same unique-name lookups as the hash
    // table in the planner. The names and their defining file come from ELF.
    let mut providers = [None; 2];
    let mut demands = [[None; 4]; 3];
    for (i, rows) in tables.iter().enumerate() {
        for (j, &s) in rows.iter().enumerate().skip(1) {
            let key = slot(s);
            match external(s, name(s)).unwrap() {
                External::Definition(_) => {
                    assert!(providers[key].replace((i, j)).is_none());
                }
                External::Demand => demands[i][j] = Some(key),
                External::WeakReference => {}
            }
        }
    }
    let mut selected = [false; 3];
    assert!(
        select::<Three>(1, &mut selected, None, |i, ask| {
            for request in demands[i] {
                if let Some(key) = request {
                    ask(providers[key]?.0);
                }
            }
            Some(())
        })
        .unwrap()
    );
    let expected = [true, demand[0] || demand[1] && demand[3], demand[1] || demand[0] && demand[2]];
    let mut compact = [None; 3];
    let mut original = [0; 3];
    for (i, rank) in SelectedOwner::positions(&selected).enumerate() {
        compact[i] = rank;
        if let Some(rank) = rank {
            original[rank.index()] = i;
        }
    }
    assert_eq!(selected, expected);
    let (address_a, address_b, addend): (u64, u64, i64) = kani::any();
    let previous_selection: [bool; 2] = kani::any();
    let (disk, len) = saved_members(previous_selection);
    let old = loaded_members(&disk[..len]);
    let previously_bound = old[observation - 1];
    let pointer = relocation(3, addend);
    let mut marked = [false; 3];
    walk::<_, Three>(
        [0],
        |rank| !std::mem::replace(&mut marked[rank], true),
        |rank, ask| {
            let i = original[rank];
            let mut visit = |row| {
                edge(
                    row,
                    &tables[i],
                    |_| None,
                    |index| compact[providers[slot(tables[i][index])]?.0].map(SelectedOwner::index),
                    ask,
                )
            };
            if i == 0 {
                Rela::visit(&pointer, &mut visit)?;
            }
            for k in 0..4 {
                if owners[k] == i && demand[k] && used[k] {
                    Rela::visit(&relocation(destinations[k] as u8, 0), &mut visit)?;
                }
            }
            Some(())
        },
    )
    .unwrap();
    let root_a = demand[0] && used[0] || !observe_b && expected[1];
    let root_b = demand[1] && used[1] || observe_b && expected[2];
    let fresh_live = [true, root_a || root_b && demand[3] && used[3], root_b || root_a && demand[2] && used[2]];
    for n in 1..=2 {
        assert_eq!(compact[n].is_some_and(|rank| marked[rank.index()]), fresh_live[n]);
    }
    let addresses = [0, address_a, address_b];
    let clean_pointer = |bound: bool| (if bound { addresses[observation] } else { 0 }).wrapping_add_signed(addend);
    let mut image: [u8; 10] = kani::any();
    let previous = image;
    image[1..9].copy_from_slice(&clean_pointer(previous_selection[observation - 1]).to_le_bytes());
    let (owner, definition) = providers[slot(observed)].unwrap();
    let current = compact[owner];
    if let Some(change) = weak_change(previously_bound, current.is_some()) {
        let target = match change {
            WeakBinding::Defined => {
                let i = original[current.unwrap().index()];
                Target { address: addresses[slot(tables[i][definition]) + 1], ..Target::default() }
            }
            WeakBinding::Undefined => Target { weak_undefined: true, ..Target::default() },
        };
        let context = Context { shared: false, pie: false, relax: false, lld: kani::any(), thread_pointer: None };
        let (field, resolved) = Rela::read(&pointer, 0).unwrap().resolve(&[None, None, None, Some(target)]).unwrap();
        assert!(apply(&mut image, 0, false, field, &resolved, &context).unwrap().is_none());
    }
    assert_eq!(u64::from_le_bytes(image[1..9].try_into().unwrap()), clean_pointer(expected[observation]));
    assert_eq!((image[0], image[9]), (previous[0], previous[9]));
    let (next_disk, len) = saved_members([selected[1], selected[2]]);
    assert_eq!(loaded_members(&next_disk[..len]), [expected[1], expected[2]]);
    kani::cover!(previously_bound && !expected[observation], "a retired member clears the weak field");
    kani::cover!(
        !previously_bound && expected[observation] && !used[0] && !used[1],
        "demand in dead code extracts the member and the weak observer keeps its definition live"
    );
}

#[kani::proof]
#[kani::unwind(6)]
fn archive_edit_demanding_neither() {
    check_archive_edit(false, false);
}

#[kani::proof]
#[kani::unwind(6)]
fn archive_edit_demanding_first() {
    check_archive_edit(true, false);
}

#[kani::proof]
#[kani::unwind(6)]
fn archive_edit_demanding_second() {
    check_archive_edit(false, true);
}

#[kani::proof]
#[kani::unwind(6)]
fn archive_edit_demanding_both() {
    check_archive_edit(true, true);
}
