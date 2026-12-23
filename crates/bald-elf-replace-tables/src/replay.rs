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

// Exercise the production caller with no changed objects. The tests supply
// individual relocations so the queue and the next parse can both be checked.
use bald_elf_replace_elf::TlsCalls;
use bald_elf_replace_plan::{Areas, Options, Plan};
use bald_elf_replace_spans::cursor::Cursor;
use bald_elf_replace_state::calls::Proof;
use bald_input_name::NameHashContext;

fn empty_plan(par: &Par, image: &Image<'_>) -> Plan {
    let keys = NameHashContext::default();
    let options = Options {
        interior: false,
        name_keys: keys.keys(),
        hidden_call_targets: &Proof::default().session(),
        fixed_local: &Default::default(),
        call_all_fixed: false,
        gc: false,
        relax: false,
        lld: false,
        exports: None,
        several: false,
        imports: Vec::new(),
        unused: &Default::default(),
        shared: None,
        unfold: &Default::default(),
        order: &|_| None,
        recorded_order: &|_| None,
        promotions: &[],
        template: None,
        library_bound: None,
    };
    let none = Cursor::new(0, 0, 0).unwrap();
    let mut areas = Areas { code: none, rodata: none, data: none, relro: none, room: 0 };
    bald_elf_replace_plan::plan(par, image, &[], &mut areas, &options).unwrap_or_else(|_| panic!("empty plan"))
}

fn attempt(
    par: &Par,
    image: &Image<'_>,
    state: &mut State,
    rows: &[Rela],
    writes: &mut Writes,
) -> Result<bool, String> {
    let plan = empty_plan(par, image);
    let (rela, relr) = super::rela_dyn(par, image, state, &[], (&plan, rows), (None, true), writes)?;
    assert!(relr.is_some());
    Ok(rela.is_some())
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for mixed relocation publication")]
fn missing_rela_only_accepts_packed_edits() {
    Par::enter(|par| {
        // Leave the packed table reachable. Either a missing tag, an
        // unmapped address or a span one byte too long forces fallback.
        for (at, value) in [(192, DT_RELAENT as u64), (208, DT_RELAENT as u64), (200, BASE + 641), (216, 257)] {
            let (mut file, mut state) = empty(62);
            file[at..at + 8].copy_from_slice(&value.to_le_bytes());
            let image = Image::parse(&file, TlsCalls::Relax).unwrap();
            assert!(image.rela_dyn().is_none());
            let kind = Machine::of(62).unwrap().kinds().relative;
            let packed = Rela { kind, offset: FIELD, sym: 0, addend: i64::MIN };
            let odd = Rela { offset: FIELD + 1, ..packed };
            let mut refused = Writes::default();
            assert_eq!(
                attempt(par, &image, &mut state.clone(), &[packed, odd], &mut refused),
                Err("the image has no .rela.dyn for new dynamic relocations".into())
            );
            // Drop all state and writes of the failed edit before retrying.
            assert!(!refused.bytes.is_empty());
            let original = state.rela_dyn;
            let mut writes = Writes::default();
            assert_eq!(attempt(par, &image, &mut state, &[packed], &mut writes), Ok(false));
            assert_eq!(state.rela_dyn, original);
            drop(image);
            writes.store_in(par, &mut file).unwrap();
            let image = Image::parse(&file, TlsCalls::Relax).unwrap();
            assert_eq!(bald_elf_replace_relr::relatives(&image, kind), [packed]);
            assert!(image.rela_dyn().is_none());
        }
    });
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for whole-table relocation publication")]
fn whole_rela_reads_unaligned_signed_rows_and_skips_missing_count() {
    Par::enter(|par| {
        let (mut file, mut state) = empty(62);
        let kind = Machine::of(62).unwrap().kinds().relative;
        let old = Rela { offset: FIELD + 16, kind: u32::MAX, sym: u32::MAX, addend: -7 };
        let new = Rela { offset: FIELD + 1, kind, sym: 0, addend: i64::MIN };
        let start = RELA + 1;
        file[start..start + 24].copy_from_slice(&old.encode());
        file[200..208].copy_from_slice(&(BASE + start as u64).to_le_bytes());
        file[216] = 25;
        file[240..248].copy_from_slice(&DT_RELAENT.to_le_bytes());
        assert!(Rela::read(&file[..start + 23], start).is_none());
        assert!(Rela::read(&file, usize::MAX).is_none());
        let image = Image::parse(&file, TlsCalls::Relax).unwrap();
        assert_eq!(image.rela_dyn(), Some((BASE + start as u64, vec![old])));
        let mut writes = Writes::default();
        assert_eq!(attempt(par, &image, &mut state, &[new], &mut writes), Ok(true));
        assert!(writes.bytes.iter().map(|w| w.0).eq([264, 280, RELA as u64, 200, 216]));
        drop(image);
        writes.store_in(par, &mut file).unwrap();
        let image = Image::parse(&file, TlsCalls::Relax).unwrap();
        assert_eq!(image.rela_dyn(), Some((BASE + RELA as u64, vec![new, old])));
        assert_eq!(image.relative_count(), None);
    });
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for the sparse checkpoint")]
fn late_sparse_refusal_discards_only_the_attempted_suffix() {
    Par::enter(|par| {
        let (mut file, mut state) = empty(62);
        state.rela_dyn = Area::new(BASE + RELA as u64, RELA as u64, 0, 24).unwrap();
        let image = Image::parse(&file, TlsCalls::Relax).unwrap();
        let kind = Machine::of(62).unwrap().kinds().relative;
        let new = Rela { offset: FIELD + 1, kind, sym: 0, addend: -1 };
        let second = Rela { offset: FIELD + 17, ..new };
        let mut refused = Writes::default();
        refused.put(560, vec![7]);
        assert_eq!(
            attempt(par, &image, &mut state.clone(), &[new, second], &mut refused),
            Err("the moved .rela.dyn is full".into())
        );
        assert!(refused.bytes.iter().map(|w| w.0).eq([560, 264, 280]));
        let mut writes = Writes::default();
        writes.put(560, vec![7]);
        assert_eq!(attempt(par, &image, &mut state, &[new], &mut writes), Ok(true));
        assert!(writes.bytes.iter().map(|w| w.0).eq([560, 264, 280, RELA as u64, 216, 248]));
        drop(image);
        writes.store_in(par, &mut file).unwrap();
        let image = Image::parse(&file, TlsCalls::Relax).unwrap();
        assert_eq!(image.rela_dyn(), Some((BASE + RELA as u64, vec![new])));
        assert_eq!(image.relative_count(), Some(1));
        assert_eq!(file[560], 7);
    });
}

#[test]
fn image_rejects_short_and_unsupported_dynamic_entries() {
    let (mut file, _) = empty(62);
    for tag in [0x6000000fu64, 0x60000011] {
        file[224..232].copy_from_slice(&tag.to_le_bytes());
        assert_eq!(
            Image::parse(&file, TlsCalls::Relax).err().as_deref(),
            Some("packed dynamic relocations are not re-placed")
        );
    }
    file[208..216].fill(0);
    assert!(Image::parse(&file, TlsCalls::Relax).is_ok());

    // A complete tag and no value. The zero tag only stops the scan
    // after the value is read. A short trailing chunk is ignored.
    file[632..].fill(0);
    file[152..160].copy_from_slice(&16u64.to_le_bytes());
    for offset in [641u64, 632] {
        file[128..136].copy_from_slice(&offset.to_le_bytes());
        assert_eq!(Image::parse(&file, TlsCalls::Relax).err().as_deref(), Some("the dynamic section is malformed"));
    }
    file[152..160].copy_from_slice(&8u64.to_le_bytes());
    assert!(Image::parse(&file, TlsCalls::Relax).is_ok());
}

#[test]
fn image_rejects_truncated_program_and_section_headers() {
    let (mut file, _) = empty(62);
    for len in [0, 6, 63] {
        assert!(Image::parse(&file[..len], TlsCalls::Relax).is_err());
    }
    for offset in [529, u64::MAX] {
        file[32..40].copy_from_slice(&offset.to_le_bytes());
        assert!(Image::parse(&file, TlsCalls::Relax).is_err());
    }
    file[32..40].copy_from_slice(&64u64.to_le_bytes());
    file[40..48].copy_from_slice(&620u64.to_le_bytes());
    file[60] = 1;
    assert!(Image::parse(&file, TlsCalls::Relax).is_err());
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for dynamic symbol admission")]
fn missing_dynsym_skips_rebuilding_but_bad_rows_do_not() {
    Par::enter(|par| {
        let (file, state) = empty(62);
        let check = |bytes: &[u8]| {
            let image = Image::parse(bytes, TlsCalls::Relax).unwrap();
            let exports = bald_elf_replace_dynsym::Exports {
                retired: Default::default(),
                defined: &[],
                added: None,
                unused: &Default::default(),
                unexported: &[],
                lld: false,
                numbered: &[],
            };
            let mut writes = Writes::default();
            let out =
                bald_elf_replace_dynsym::rewrite(par, &image, &mut state.clone(), &exports, (&[], &[]), &mut writes);
            assert!(writes.bytes.is_empty());
            out.map(|rebuilt| rebuilt.is_some())
        };
        assert_eq!(check(&file), Ok(false));
        // Three section headers at 640. Index 1 is a single undefined
        // symbol at 320, linked to the string section at index 2.
        let mut valid = [0u8; 832];
        valid[..640].copy_from_slice(&file);
        valid[40..48].copy_from_slice(&640u64.to_le_bytes());
        valid[58] = 64;
        valid[60] = 3;
        valid[345] = b'a';
        valid[704 + 4] = 11;
        valid[704 + 24..704 + 32].copy_from_slice(&320u64.to_le_bytes());
        valid[704 + 32] = 24;
        valid[704 + 40] = 2;
        valid[768 + 4] = 3;
        valid[768 + 24..768 + 32].copy_from_slice(&344u64.to_le_bytes());
        valid[768 + 32] = 3;
        assert_eq!(check(&valid), Ok(false));
        let mut file = valid;
        file[704 + 24..704 + 32].copy_from_slice(&832u64.to_le_bytes());
        assert_eq!(check(&file), Err("the image's .dynsym is malformed".into()));
        let mut file = valid;
        file[704 + 40] = 99;
        assert_eq!(check(&file), Err("the image's .dynstr is malformed".into()));
        let mut file = valid;
        file[326..328].copy_from_slice(&u16::MAX.to_le_bytes());
        assert_eq!(check(&file), Err("the image's .dynsym is malformed".into()));
        let mut file = valid;
        file[320] = 3;
        assert_eq!(check(&file), Err("an imported name is malformed".into()));
    });
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for sparse admission")]
fn sparse_rela_uses_the_reserved_span_before_load_mapping() {
    Par::enter(|par| {
        let (mut file, mut state) = empty(62);
        let address = BASE + 641;
        state.rela_dyn = Area::new(address, RELA as u64, 0, 24).unwrap();
        file[200..208].copy_from_slice(&address.to_le_bytes());
        let image = Image::parse(&file, TlsCalls::Relax).unwrap();
        assert!(image.rela_dyn().is_none());
        let kind = Machine::of(62).unwrap().kinds().relative;
        let row = Rela { offset: FIELD + 1, kind, sym: 0, addend: -1 };
        let mut writes = Writes::default();
        assert_eq!(attempt(par, &image, &mut state, &[row], &mut writes), Ok(true));
        assert!(writes.bytes.iter().map(|w| w.0).eq([264, 280, RELA as u64, 216, 248]));
        drop(image);
        writes.store_in(par, &mut file).unwrap();
        assert_eq!(Rela::read(&file, RELA), Some(row));
    });
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for renumbering on a whole-table retry")]
fn rejected_symbol_index_does_not_publish_the_packed_prefix() {
    Par::enter(|par| {
        let (mut file, mut state) = empty(62);
        let image = Image::parse(&file, TlsCalls::Relax).unwrap();
        let plan = empty_plan(par, &image);
        let exports = bald_elf_replace_dynsym::Rebuilt {
            sections: vec![],
            index: vec![0],
            removed: vec![],
            versioned: None,
            unimported: vec![],
        };
        let kind = Machine::of(62).unwrap().kinds().relative;
        let packed = Rela { offset: FIELD, kind, sym: 0, addend: i64::MIN };
        let bad = Rela { offset: FIELD + 1, kind: 1, sym: 7, addend: -1 };
        let mut refused = Writes::default();
        let failed = super::rela_dyn(
            par,
            &image,
            &mut state.clone(),
            &[],
            (&plan, &[packed, bad]),
            (Some(&exports), true),
            &mut refused,
        );
        assert_eq!(failed.err().as_deref(), Some("a dynamic relocation names an export that goes"));
        assert!(refused.bytes.iter().any(|w| w.0 == FIELD - BASE));
        let new = Rela { offset: FIELD + 1, addend: -1, ..packed };
        let mut writes = Writes::default();
        super::rela_dyn(par, &image, &mut state, &[], (&plan, &[new]), (Some(&exports), true), &mut writes).unwrap();
        assert!(writes.bytes.iter().map(|w| w.0).eq([264, 280, RELA as u64, 200, 216, 248]));
        drop(image);
        writes.store_in(par, &mut file).unwrap();
        let image = Image::parse(&file, TlsCalls::Relax).unwrap();
        assert_eq!(image.rela_dyn(), Some((BASE + RELA as u64, vec![new])));
        assert_eq!(file[576..584], [0x5a; 8]);
    });
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for dynamic relocation tables")]
fn dynamic_records_match_unaligned_scalar_rows_across_the_parallel_cutoff() {
    let count = (1usize << 16) + 1;
    let records: Vec<_> = (0..count)
        .map(|i| Rela {
            offset: u64::MAX - i as u64,
            sym: u32::MAX - i as u32,
            kind: (i * 13) as u32,
            addend: i64::MIN + i as i64,
        })
        .collect();
    let mut bytes = vec![0xa5];
    bytes.extend(records.iter().flat_map(|r| r.encode()));
    Par::enter(|par| {
        for len in [count - 2, count - 1, count] {
            let at = 1 + len * bald_elf_replace_elf::RELA_SIZE;
            let table = &bytes[1..bytes.len().min(at + 17)];
            let decoded = Rela::records(Some(par), table).unwrap();
            assert_eq!(decoded, records[..len]);
            assert_eq!(decoded, Rela::records(None, table).unwrap());
            assert_eq!(super::encode(par, &decoded), bytes[1..at]);
        }
    });
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for retained dynamic relocations")]
fn retained_batches_match_a_full_stable_partition() {
    Par::enter(|par| {
        let (header, mut state) = empty(bald_elf_types::EM_X86_64);
        let mut bytes = header[..RELA].to_vec();
        let kind = Machine::X86_64.kinds().relative;
        let split = 16_393u64;
        let row = |i: u64, relative: bool| Rela {
            offset: BASE + i * 8,
            sym: if relative { 0 } else { 73 },
            kind: if relative { kind } else { 1 },
            addend: -(i as i64),
        };
        let old: Vec<_> = (0..65_537).map(|i| row(i, i < split)).collect();
        bytes.extend(old.iter().flat_map(|r| r.encode()));
        let length = bytes.len() as u64;
        let size = length - RELA as u64;
        for (at, value) in [(96, length), (104, length), (216, size), (248, split)] {
            bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
        }
        state.rela_dyn = Area::new(BASE + RELA as u64, RELA as u64, size, size + 1024).unwrap();
        let new = [row(16, true), row(3, false), row(17, true), row(3, false)];
        let gone = |at| [0, 8191, 8192, 8193, split - 1, split, split + 8192, 65536].contains(&((at - BASE) / 8));
        let rebuild = |data: &[u8]| {
            let image = Image::parse(data, bald_elf_replace_elf::TlsCalls::Keep).unwrap();
            super::retained_table(par, &image, &state, &gone, kind, &new)
        };
        let (parts, n) = rebuild(&bytes).unwrap();
        let mut all: Vec<_> = old.into_iter().filter(|r| !gone(r.offset)).chain(new).collect();
        let ordered = Ordered::new(&mut all, kind);
        assert_eq!(ordered.prefix().len() as u64, n);
        assert_eq!(parts.concat(), super::encode(par, ordered.records));
        for (at, value) in
            [(200, BASE + RELA as u64 + 1), (216, size - 1), (248, split - 1), (248, split + 1), (248, u64::MAX)]
        {
            let mut altered = bytes.clone();
            altered[at..at + 8].copy_from_slice(&value.to_le_bytes());
            assert!(rebuild(&altered).is_none());
        }
        let late = RELA + 65536 * 24 + 8;
        bytes[late..late + 4].copy_from_slice(&kind.to_le_bytes());
        assert!(rebuild(&bytes).is_none());
    });
}
