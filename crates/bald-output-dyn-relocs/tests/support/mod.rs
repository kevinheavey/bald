use bald_address_domains::FileOffset;
use bald_elf_types::{Arch, SHF_ALLOC, SHT_RELR};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_records::relr::{EntrySize, RelrPass, ReservedTable, SettledTable, settle};
use bald_output_dyn_records::context::{RelocationInfo, RelocationLayout};
use bald_output_dyn_relocs::write_relr;
use bald_parallel_write::image::ImageMut;
use bald_test_support_output_section::section;

pub fn write_section(arch: Arch, words: &[u64], offset: u64, len: u64, out: &mut [u8]) -> anyhow::Result<()> {
    let size = EntrySize::of(arch);
    let width = size.bytes();
    // Vary the final section independently so even a settled encoding
    // must pass the writer's bounds and alignment checks.
    let reservation = ReservedTable { bytes: width * words.len() as u64, words };
    let RelrPass::Ready(table) = settle(&mut 0, Some(reservation), size, true) else { unreachable!() };
    write_settled(arch, table, offset, len, out)
}

pub fn write_settled(
    arch: Arch,
    table: Option<SettledTable<&[u64]>>,
    offset: u64,
    len: u64,
    out: &mut [u8],
) -> anyhow::Result<()> {
    let width = EntrySize::of(arch).bytes();
    let mut sec = section(b".relr.dyn", SHF_ALLOC, SHT_RELR, len, width, 0);
    sec.offset = FileOffset::new(offset);
    let layout = RelocationLayout {
        compare_reused: false,
        cet: None,
        arch,
        lld: true,
        outsecs: &[sec],
        placements: &[],
        got: &Default::default(),
        got_addr: 0,
        got_sec: None,
        iplt_resolvers: &[],
        iplt: &Default::default(),
        ifunc_sections: None,
        eh: None,
        abs64_sites: &[],
        auth_data_sites: None,
        global_flags: &[],
        merge: &[],
        values: &[],
        tls_base: 0,
        pie: true,
        shared: false,
        addends: &Default::default(),
        deletions: &Default::default(),
    };
    let info = RelocationInfo {
        got_first: false,
        tlsdesc: None,
        memtag: None,
        auth_relr: false,
        rela_dyn_sec: None,
        relr_dyn_sec: Some(OutputSectionId::from_u32(0)),
        rela_plt_sec: None,
        relacount: 0,
        plt_symbol_count: 0,
        glob_dat: &[],
        copies: &[],
        copy_aliases: &[],
        preemptible: &Default::default(),
        unaligned_base: None,
        dynsym_map: &Default::default(),
        loader: true,
    };
    write_relr(&mut ImageMut::new(out), layout, info, table)
}

#[cfg(not(kani))]
pub fn emit(arch: Arch, words: &[u64], slots: usize) -> Vec<u8> {
    let mut bytes = vec![0xa5; slots * arch.word_size() as usize];
    write_section(arch, words, 0, bytes.len() as u64, &mut bytes).unwrap();
    bytes
}

#[cfg(not(kani))]
pub mod image;
