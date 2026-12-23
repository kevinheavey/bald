use super::*;
use bald_address_domains::FileOffset;
use bald_elf_types::{SHF_ALLOC, SHT_DYNAMIC, SHT_DYNSYM, SHT_PROGBITS};
use bald_parallel_write::SharedMut;
use bald_test_support_output_section::section;

fn dynamic(
    dynsym: OutputSectionId,
    dynstr: OutputSectionId,
    table: OutputSectionId,
) -> bald_layout_types::DynamicLayout {
    bald_layout_types::DynamicLayout {
        tlsdesc: None,
        dt_flags: 0,
        dt_flags_1: 0,
        gnu_flags_1: 0,
        relacount: 0,
        address_dependent: Default::default(),
        ifunc_textrel: false,
        android_reloc_count: 0,
        interp_sec: None,
        interp_phdr: None,
        dynsym_sec: dynsym,
        dynstr_sec: dynstr,
        hash_sec: None,
        gnu_hash_sec: None,
        rela_dyn_sec: None,
        input_relocations: None,
        relr_dyn_sec: None,
        rela_plt_sec: None,
        plt: Default::default(),
        dynamic_sec: table,
        init_symbol: None,
        fini_symbol: None,
        init_array_sec: None,
        fini_array_sec: None,
        preinit_array_sec: None,
        gnu_version_sec: None,
        gnu_version_r_sec: None,
        gnu_version_d_sec: None,
        dyn_count: 0,
        memtag: None,
        memtag_globals: None,
        auth_relr: None,
    }
}

#[test]
fn linker_contents_end_before_hosted_inputs() {
    let id = OutputSectionId::from_usize_unchecked;
    let outsecs = [
        section(b".rela.dyn", SHF_ALLOC, SHT_PROGBITS, 72, 8, 0),
        section(b".relr.dyn", SHF_ALLOC, SHT_PROGBITS, 16, 8, 0),
    ];
    let own = [(id(0), 0, 48)];
    assert_eq!(own_size(&outsecs, &own, id(0)), 48);
    assert_eq!(own_size(&outsecs, &own, id(1)), 16);
}

/// An input section named `.dynsym` follows the linker's symbols in their
/// output section, and the content arm copies it while this arm runs.
#[test]
fn byte_order_pass_leaves_hosted_inputs_to_their_copy() {
    let id = OutputSectionId::from_usize_unchecked;
    let mut outsecs = [
        section(b".dynsym", SHF_ALLOC, SHT_DYNSYM, 48, 8, 0),
        section(b".dynstr", SHF_ALLOC, SHT_PROGBITS, 0, 1, 0),
        section(b".dynamic", SHF_ALLOC, SHT_DYNAMIC, 0, 8, 0),
    ];
    outsecs[1].offset = FileOffset::new(48);
    outsecs[2].offset = FileOffset::new(48);
    let layout = dynamic(id(0), id(1), id(2));
    let input: [u8; 24] = std::array::from_fn(|i| i as u8 + 1);
    let mut image = [0u8; 48];
    image[..24].copy_from_slice(&input);
    let view = SharedMut::new(&mut image);
    bald_test_support_par::par(|par| {
        std::thread::scope(|scope| {
            // SAFETY: the copy's own range of the output.
            scope.spawn(|| unsafe { view.range(24..48) }.copy_from_slice(&input));
            // SAFETY: this arm accesses only the linker's own table.
            let mut out = unsafe { ImageMut::from_shared(view) };
            swap_tables(par, &mut out, Arch::S390x, (&outsecs, &[(id(0), 0, 24)]), &layout, 0);
        });
    });
    assert_eq!(image[24..], input);
    assert_eq!(image[..4], [4, 3, 2, 1]);
}
