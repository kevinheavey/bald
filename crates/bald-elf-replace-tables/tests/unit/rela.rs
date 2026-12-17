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
