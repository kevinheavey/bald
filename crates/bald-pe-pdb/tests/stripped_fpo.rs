//! The stripped public PDB a full write emits beside the full one.
use bald_pdb_model::Module;
use bald_pdb_msf::msf::Reader;

#[test]
fn stripped_fpo_references_only_its_own_names() {
    bald_test_support_par::par(|par| {
        let mut frame = [0; 32];
        frame[..4].copy_from_slice(&0x1234u32.to_le_bytes());
        let old_fpo = vec![0xa5; 16];
        let mut modules = [Module {
            name: "source.obj".into(),
            sources: vec!["private_source.c".into()],
            frame_data: vec![(frame, "$T0 $ebp =".into())],
            old_fpo: old_fpo.clone(),
            ..Module::default()
        }];
        let mut public = Vec::new();
        bald_pe_pdb::write_pdb_with_prepared_types_timed(
            par,
            [0x22; 16],
            0x14c,
            &mut modules,
            &[],
            &[],
            Default::default(),
            None,
            &mut |_| {},
            &mut |size, fill| fill(&mut vec![0; size]),
            Some(&mut |size, fill| {
                public.resize(size, 0);
                fill(&mut public)
            }),
        )
        .unwrap();
        let pdb = Reader::new(&public).unwrap();
        let dbi = pdb.stream(par, 3).unwrap().unwrap();
        let debug = [24, 28, 32, 36, 40, 52]
            .into_iter()
            .map(|at| u32::from_le_bytes(dbi[at..at + 4].try_into().unwrap()) as usize)
            .sum::<usize>()
            + 64;
        let debug_stream = |slot: usize| {
            let at = debug + slot * 2;
            let index = u16::from_le_bytes(dbi[at..at + 2].try_into().unwrap()) as usize;
            pdb.stream(par, index).unwrap().unwrap()
        };
        assert_eq!(debug_stream(0), old_fpo);
        let new = debug_stream(9);
        assert_eq!(&new[..4], &frame[..4]);
        let name = u32::from_le_bytes(new[20..24].try_into().unwrap()) as usize;
        let strings = pdb.stream(par, 6).unwrap().unwrap();
        assert!(strings[12 + name..].starts_with(b"$T0 $ebp =\0"));
        assert!(!public.windows(b"private_source.c".len()).any(|bytes| bytes == b"private_source.c"));
    })
}
