//! Emit the public PDB directly from the full writer's shared tables.
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder as _, Le};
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
            indexes: bald_pdb_dbi::IndexStreams::new(GLOBALS)?,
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
    (guid, age): ([u8; 16], u32),
    modules: &[Module<'_>],
    mut dbi: Vec<u8>,
    public: PublicStreams<'_>,
    name_ids: &bald_pdb_name_table::NameIds,
    page_size: Option<usize>,
    writer: &mut OutputWriter<'_>,
) -> Result<()> {
    let mut info = info_stream(guid, &[("/names".into(), 6)])?;
    Le::put_at::<u32>(&mut info, 8, age);
    Le::put_at::<u32>(&mut dbi, 8, age);
    let (empty_types, _) = bald_codeview_type_stream::stream(par, Default::default(), u16::MAX)?;
    let globals = bald_pdb_index::index::hash_stream(par, &[])?;

    // The full /names table also holds source paths and private names. Copy
    // only names referenced by FPO programs, then translate their offsets.
    let (names, new_fpo) = if let Some(frames) = public.new_fpo {
        let mut program_ids = FxHashMap::default();
        let mut buffer = vec![0];
        for (_, program) in modules.iter().flat_map(|module| &module.frame_data) {
            if !program_ids.contains_key(program.as_str()) {
                program_ids.insert(program.as_str(), std::num::NonZeroU32::try_from(u32::try_from(buffer.len())?)?);
                buffer.extend_from_slice(&bald_input_file_name::restore(program.as_bytes()));
                buffer.push(0);
            }
        }
        let names = bald_pdb_model::names::encode(
            &buffer,
            program_ids.iter().map(|(name, &id)| bald_pdb_name_table::name_entry(name, id)),
        )?;
        let remap: FxHashMap<_, _> =
            program_ids.into_iter().map(|(name, id)| (name_ids[name].get(), id.get())).collect();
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
        &dbi,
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
    bald_pdb_msf_file::write::write_msf(par, &streams, page_size, writer)
}
