//! Emit the public PDB directly from the full writer's shared tables.
use anyhow::Result;
use bald_pdb_dbi::{DbiExtra, DbiModule, stripped_dbi_stream};
use bald_pdb_model::{Module, OutputWriter, info_stream};
use rustc_hash::FxHashMap;

pub(super) struct PublicStreams<'a> {
    pub records: &'a [u8],
    pub index: &'a [u8],
    pub sections: &'a [u8],
    pub new_fpo: Option<&'a [u8]>,
    pub old_fpo: Option<&'a [u8]>,
}

const GLOBALS: u16 = 7;
const FPO: u16 = GLOBALS + 4;

pub(super) fn dbi(machine: u16, dbi_modules: &[DbiModule<'_>], extra: DbiExtra<'_>) -> Result<Vec<u8>> {
    stripped_dbi_stream(
        machine,
        dbi_modules,
        &DbiExtra {
            global_index: GLOBALS,
            linker_pdb: None,
            new_fpo: extra.new_fpo.map(|_| FPO),
            old_fpo: extra.old_fpo.map(|_| FPO + u16::from(extra.new_fpo.is_some())),
            ..extra
        },
    )
}

#[expect(clippy::too_many_arguments, reason = "the stripped PDB's parts, and the link's Par")]
pub(super) fn write(
    par: &bald_par::Par,
    guid: [u8; 16],
    modules: &[Module<'_>],
    dbi: &[u8],
    public: PublicStreams<'_>,
    name_ids: &super::NameIds,
    page_size: Option<usize>,
    writer: &mut OutputWriter<'_>,
) -> Result<()> {
    let info = info_stream(guid, &[("/names".into(), 6)])?;
    let (empty_types, _) = bald_codeview_types::stream(par, Default::default(), u16::MAX)?;
    let globals = bald_pdb_index::index::hash_stream(par, &[])?;

    // The full /names table also holds source paths and private names. Copy
    // only names referenced by FPO programs, then translate their offsets.
    let (names, new_fpo) = if let Some(frames) = public.new_fpo {
        let mut program_ids = FxHashMap::default();
        let mut buffer = vec![0];
        for (_, program) in modules.iter().flat_map(|module| &module.frame_data) {
            if !program_ids.contains_key(program.as_str()) {
                program_ids.insert(program.as_str(), u32::try_from(buffer.len())?);
                buffer.extend_from_slice(&bald_input_file_name::restore(program.as_bytes()));
                buffer.push(0);
            }
        }
        let names = bald_pdb_model::names::encode(
            &buffer,
            program_ids.iter().map(|(name, &id)| {
                (bald_pdb_model::hash_string_v1(&bald_input_file_name::restore(name.as_bytes())), id)
            }),
        )?;
        let remap: FxHashMap<_, _> = program_ids.into_iter().map(|(name, id)| (name_ids[name], id)).collect();
        let mut frames = frames.to_vec();
        for frame in frames.as_chunks_mut::<32>().0 {
            let original = u32::from_le_bytes(frame[20..24].try_into().unwrap());
            frame[20..24].copy_from_slice(&remap[&original].to_le_bytes());
        }
        (names, Some(frames))
    } else {
        (bald_pdb_model::names::encode(&[0], std::iter::empty())?, None)
    };
    let mut streams: Vec<&[u8]> = vec![
        &[],
        &info,
        &empty_types,
        dbi,
        &empty_types,
        &[],
        &names,
        &globals,
        public.index,
        public.records,
        public.sections,
    ];
    streams.extend(new_fpo.as_deref());
    streams.extend(public.old_fpo);
    bald_pdb_msf_write::write::write_msf(par, &streams, page_size, writer)
}

#[cfg(test)]
mod tests {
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
            super::super::write_pdb_with_prepared_types_timed(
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
}
