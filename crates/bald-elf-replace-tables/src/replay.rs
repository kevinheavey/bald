//! Exercise the actual vector, sort, parallel iterator, file and parser
//! operations substituted or isolated in the bounded proofs.
use super::{Image, Ordered, Rela, State, Writes, in_place};
use bald_elf_replace_arch::{Kinds, Machine};
use bald_elf_replace_elf::Segment;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_types::{
    DT_RELA, DT_RELACOUNT, DT_RELAENT, DT_RELASZ, DT_RELR, DT_RELRENT, DT_RELRSZ, PT_DYNAMIC, PT_LOAD,
};
use bald_par::Par;

const BASE: u64 = 1 << 32;
const RELA: usize = 384;
const RELR: usize = 512;
const FIELD: u64 = BASE + 576;
const LANES: usize = 3;
const STATES: usize = 1 << (LANES * 2);

fn empty(machine: u16) -> ([u8; 640], State) {
    let mut bytes = [0; 640];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    bytes[16] = 3;
    bytes[18..20].copy_from_slice(&machine.to_le_bytes());
    bytes[20] = 1;
    bytes[32] = 64;
    bytes[52] = 64;
    bytes[54] = 56;
    bytes[56] = 2;
    let segment = |kind, offset, size| Segment {
        kind,
        flags: 6,
        offset,
        vaddr: BASE + offset,
        filesz: size,
        memsz: size,
        align: 8,
    };
    bytes[64..120].copy_from_slice(&segment(PT_LOAD, 0, 640).encode());
    bytes[120..176].copy_from_slice(&segment(PT_DYNAMIC, 192, 128).encode());
    let tags = [
        (DT_RELA, BASE + RELA as u64),
        (DT_RELASZ, 0),
        (DT_RELAENT, 24),
        (DT_RELACOUNT, 0),
        (DT_RELR, BASE + RELR as u64),
        (DT_RELRSZ, 0),
        (DT_RELRENT, 8),
    ];
    for (row, (tag, value)) in bytes[192..].as_chunks_mut::<16>().0.iter_mut().zip(tags) {
        row[..8].copy_from_slice(&tag.to_le_bytes());
        row[8..].copy_from_slice(&value.to_le_bytes());
    }
    bytes[RELA..].fill(0x5a);
    let table = |offset, room| Area::new(BASE + offset, offset, 0, room).unwrap();
    let state = State { rela_dyn: table(RELA as u64, 96), relr: table(RELR as u64, 32), ..State::default() };
    (bytes, state)
}

// Each ordered pair of states exactly once, chaining every output into
// the next input. The diagonal edits also change addends.
fn history() -> Vec<usize> {
    let mut next = [0; STATES];
    let mut path = vec![0];
    let mut visits = Vec::new();
    while let Some(&state) = path.last() {
        if next[state] == STATES {
            visits.push(path.pop().unwrap());
        } else {
            path.push(next[state]);
            next[state] += 1;
        }
    }
    assert_eq!(visits.len(), STATES * STATES + 1);
    assert_eq!(visits[0], 0);
    visits
}

fn choice(state: usize, slot: usize) -> usize {
    (state >> (2 * slot)) & 3
}
fn row(kinds: Kinds, state: usize, slot: usize, step: usize) -> Option<Rela> {
    let (kind, sym, delta) = match choice(state, slot) {
        1 => (kinds.relative, 0, 2),
        2 => (kinds.relative, 0, 1),
        3 => (kinds.symbolic, 1 + slot as u32, 0),
        _ => return None,
    };
    let addend = (step as i64 * 17 + slot as i64).rotate_left(51);
    Some(Rela { offset: FIELD + slot as u64 * 16 + delta, kind, sym, addend })
}

fn walk(par: &Par, machine: u16, sequence: &[usize]) {
    let kinds = Machine::of(machine).unwrap().kinds();
    let (mut file, mut state) = empty(machine);
    let mut live = [None; LANES];
    let mut suffix = Vec::new();
    let mut refused = 0;
    for (step, pair) in sequence.windows(2).enumerate() {
        let changed = |i| pair[0] == pair[1] || choice(pair[0], i) != choice(pair[1], i);
        let gone = |at: u64| changed(((at - FIELD) / 16) as usize);
        let mut new = Vec::new();
        for (i, current) in live.iter_mut().enumerate().rev() {
            if changed(i) {
                *current = row(kinds, pair[1], i, step);
                new.extend(*current);
            }
        }
        suffix.retain(|r: &Rela| !gone(r.offset));
        suffix.extend(new.iter().copied().filter(|r| r.kind != kinds.relative));
        let mut expected = live.iter().flatten().copied().collect::<Vec<_>>();
        let mut whole =
            expected.iter().copied().filter(|r| r.kind != kinds.relative || r.offset % 2 == 1).collect::<Vec<_>>();
        let whole_order = whole.clone();
        let ordered = Ordered::new(&mut whole, kinds.relative);
        let by_class = |relative| whole_order.iter().filter(move |r| (r.kind == kinds.relative) == relative);
        assert!(ordered.records.iter().eq(by_class(true).chain(by_class(false))));
        let mut writes = Writes::default();
        let image = Image::parse(&file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let (rest, extent) =
            bald_elf_replace_relr::rewrite(&image, &mut state, &gone, &new, kinds.relative, true, &mut writes).unwrap();
        assert!(extent.is_some());
        // A release of exactly one fewer byte cannot publish the
        // growth. Discard its staged writes before trying with room.
        let needed = ordered.records.len() as u64 * 24;
        let old = state.rela_dyn;
        if needed > old.used() {
            state.rela_dyn = Area::new(old.vaddr(), old.offset(), old.used(), needed - 1).unwrap();
            let mut discarded = Writes::default();
            assert!(in_place(par, &image, &state, &gone, &rest, &mut discarded).is_none());
            assert!(!discarded.bytes.is_empty());
            state.rela_dyn = old;
            refused += 1;
        }
        let (updated, count) = in_place(par, &image, &state, &gone, &rest, &mut writes).unwrap();
        assert_eq!(count as usize, ordered.prefix().len());
        assert_eq!(updated.used(), 24 * ordered.records.len() as u64);
        state.rela_dyn = updated;
        // The caller publishes size and prefix after success. These are
        // the fixture's DT_RELASZ and DT_RELACOUNT value destinations.
        writes.put(216, updated.used().to_le_bytes().to_vec());
        writes.put(248, count.to_le_bytes().to_vec());
        drop(image);
        // Compare every byte, including padding and stale table tails,
        // with the sequential queue semantics used by the replay proof.
        let mut expected_file = file;
        for (at, bytes) in &writes.bytes {
            let start = usize::try_from(*at).unwrap();
            expected_file[start..start + bytes.len()].copy_from_slice(bytes);
        }
        writes.store_in(par, &mut file).unwrap();
        assert_eq!(file, expected_file);

        let image = Image::parse(&file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        assert_eq!(image.relative_count(), Some(count));
        let (address, mut residual) = image.rela_dyn().unwrap();
        assert_eq!(address, BASE + RELA as u64);
        assert_eq!(&residual[count as usize..], &suffix);
        assert!(residual[..count as usize].iter().all(|r| r.kind == kinds.relative && r.offset % 2 == 1));
        let mut packed = bald_elf_replace_relr::relatives(&image, kinds.relative);
        assert!(packed.iter().all(|r| r.offset % 2 == 0));
        packed.append(&mut residual);
        packed.sort_unstable_by_key(|r| r.offset);
        expected.sort_unstable_by_key(|r| r.offset);
        assert_eq!(packed, expected, "machine {machine}, transition {pair:?}");
        assert!(file[RELA + 96..RELR].iter().all(|&b| b == 0x5a));
        assert!(file[RELR + 32..576].iter().all(|&b| b == 0x5a));
    }
    // Each lane has two residual choices and two other choices. The
    // number of states with each table size is 8, 24, 24, 8.
    assert_eq!(refused, 8 * (24 + 24 + 8) + 24 * (24 + 8) + 24 * 8);
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for the real sparse rewrite")]
fn all_mixed_three_slot_transitions_reopen_the_intended_records() {
    let sequence = history();
    let mut seen = vec![false; STATES * STATES];
    for pair in sequence.windows(2) {
        seen[pair[0] * STATES + pair[1]] = true;
    }
    assert!(seen.into_iter().all(|v| v));
    Par::enter(|par| {
        for machine in [62, 183, 243] {
            walk(par, machine, &sequence);
        }
    });
}

include!("../tests/unit/rela.rs");
