use bald_elf_abi::Shdr;
use bald_input_relocations::RelaTables;
use bald_input_storage::LinkStorage;
use bald_input_types::{ComdatGroup, NAME_SHARDS, ObjectFile};

// A plain ObjectFile. Only the section count and the COMDAT membership
// matter after resolution; `probe` fills the per-shard ordering tables.
fn file<'a>(storage: &'a LinkStorage, sections: &'a [Shdr], comdat_groups: &'a [ComdatGroup<'a>]) -> ObjectFile<'a> {
    ObjectFile {
        name: "gc.o",
        storage,
        sections,
        data: &[],
        cache_record: None,
        e_machine: 62,
        elf32: false,
        big_endian: false,
        e_flags: 0,
        origin: Default::default(),
        name_flags: Default::default(),
        section_features: Default::default(),
        common_storage: None,
        has_deplibs: false,
        attributes_section: None,
        shstrtab: &[],
        symbols: &[],
        strtab: &[],
        shndx_ext: &[],
        first_global: 0,
        relas: RelaTables::empty(),
        lazy_relas: &[],
        local_frames: None,
        alloc_rela_count: 0,
        nonalloc_relocations: false,
        comdat_groups,
        comdat_order: &[],
        comdat_offsets: &[0; NAME_SHARDS + 1],
        comdat_bytes: &[],
        gsym_meta: &[],
        sec_name_lens: &[],
        sec_class: &[],
        copied_bytes: 0,
        section_sizes: Default::default(),
        merge_bytes: 0,
        versioned_globals: false,
        symbol_features: Default::default(),
        has_merge_symbol: false,
        may_have_link_order: false,
        unknown_alloc_type: false,
        link_order_sections: &[],
        version_codes: &[],
        place_hints: &[],
        decompressed: None,
    }
}

use bald_input_types::{ComdatGroupId, SectionId};
use bald_par::Par;
use comdat::dedup_comdats;

fn probe(par: &Par, storage: &LinkStorage, code: usize, reverse: bool, many: bool) -> u32 {
    let sections = [Shdr {
        sh_name: 0,
        sh_type: 1,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 1,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    }; 4];
    let first = [SectionId::from_u32(1), SectionId::from_u32(2)];
    let second = [SectionId::from_u32(3)];
    let invalid = [SectionId::from_u32(4)];
    let groups: [ComdatGroup; 4] = std::array::from_fn(|i| {
        let tag = code / 6usize.pow(i as u32) % 6;
        ComdatGroup {
            confirm: if tag == 1 { 29 } else { 17 },
            sig_len: if tag == 2 { 2 } else { 1 },
            shard: if tag == 3 { 15 } else { 0 },
            comdat: tag != 4,
            members: if tag == 5 {
                &invalid
            } else if i % 2 == 0 {
                &first
            } else {
                &second
            },
        }
    });
    let mut offsets = [[0; NAME_SHARDS + 1]; 2];
    let mut order = [[ComdatGroupId::from_u32(0), ComdatGroupId::from_u32(1)]; 2];
    for (fi, pair) in groups.chunks_exact(2).enumerate() {
        order[fi].sort_by_key(|gi| pair[gi.index()].shard);
        for group in pair {
            for off in &mut offsets[fi][group.shard_index() + 1..] {
                *off += 1;
            }
        }
    }
    let files: [ObjectFile; 2] = std::array::from_fn(|fi| {
        let mut obj = file(storage, &sections, &groups[2 * fi..2 * fi + 2]);
        obj.comdat_order = &order[fi];
        obj.comdat_offsets = &offsets[fi];
        if reverse {
            obj.origin = obj.origin.try_with_load_order(2 - fi, false).unwrap();
        }
        obj
    });
    // Add files without groups to take the parallel file walk. Both
    // routes must agree with the same model, also on rejected members.
    let empty = file(storage, &sections, &[]);
    let mut inputs = [&empty; 32];
    inputs[..2].copy_from_slice(&[&files[0], &files[1]]);
    let inputs = if many { &inputs[..] } else { &inputs[..2] };
    let (Ok(result), ()) = dedup_comdats(par, storage, inputs, true, |_| ()) else {
        return 256;
    };
    assert!(result.masks[2..].iter().all(Option::is_none));
    let mut bits = 0;
    for (fi, mask) in result.masks.iter().enumerate() {
        if let Some(mask) = mask {
            assert_eq!(mask.len(), 4);
            for (index, &bit) in mask.iter().enumerate() {
                bits |= u32::from(bit) << (4 * fi + index);
            }
        }
    }
    bits
}

fn main() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    Par::install(&pool, |par| {
        let storage = LinkStorage::new();
        for reverse in [false, true] {
            for code in 0..6usize.pow(4) {
                for many in [false, true] {
                    println!("{}", probe(par, &storage, code, reverse, many));
                }
            }
        }
    });
}
