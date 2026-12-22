use bald_args_elf::HashStyle;
use bald_elf_abi::Sym;
use bald_input_name::NameHashContext;
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_dyn_select::ImportFlags;
use bald_layout_types::{CopyAlias, CopyRelocationId, DynStringOffset};
use bald_test_support_resolution::empty_resolution;
use bytemuck::Zeroable as _;

#[test]
fn symbol_count_includes_null_aliases_and_sparse_target_slots() {
    let keys = NameHashContext::default();
    keys.install(&[0; bald_input_name::NH_KEY_WORDS]);
    let resolution = empty_resolution(keys.keys(), Vec::new());
    let mut metadata = bald_test_support_dyn_info::build(
        &resolution,
        &[],
        &ImportFlags::Sparse(Default::default()),
        &[],
        HashStyle::Gnu,
    );
    let index = DynamicSymbolId::from_u32;
    let name = DynStringOffset::from_usize_unchecked(0);
    assert_eq!(metadata.dynsym_len(), 1);
    std::sync::Arc::make_mut(&mut metadata.dynsyms).push(GlobalId::from_u32(0));
    metadata.copy_aliases.push(CopyAlias {
        name,
        copy: CopyRelocationId::from_usize_unchecked(0),
        index: index(2),
        sym_type: bald_elf_types::STT_OBJECT,
        weak: false,
        copy_record: false,
        size: 8,
    });
    assert_eq!(metadata.checked_dynsym_len(), Some(3));
    metadata.sparc_registers.push((index(1), Sym::zeroed()));
    assert_eq!(metadata.dynsym_len(), 3);
    metadata.sparc_registers.push((index(11), Sym::zeroed()));
    metadata.unaligned_base = Some((index(6), name));
    assert_eq!(metadata.dynsym_len(), 12);
    metadata.unaligned_base = Some((index(15), name));
    assert_eq!(metadata.checked_dynsym_len(), Some(16));

    // The last possible index requires one more entry than an ELF count can hold.
    metadata.unaligned_base = Some((index(u32::MAX), name));
    let count = metadata.checked_dynsym_len();
    assert_eq!(count, (u32::MAX as usize).checked_add(1));
    assert!(count.is_none_or(|n| n > u32::MAX as usize));
}

#[test]
fn large_dynamic_names_and_hashes_stay_paired_across_runs() {
    use bald_resolve_types::{Definition, Global};
    let keys = NameHashContext::default();
    keys.install(&[0; bald_input_name::NH_KEY_WORDS]);
    // Two complete runs and a one-name tail. Vary the byte lengths around
    // both boundaries so a run cannot assume a fixed stride.
    let names: Vec<_> = (0..8193).map(|i| format!("export_{i}_{}", "x".repeat(i % 29)).into_bytes()).collect();
    let globals = names
        .iter()
        .map(|name| {
            let mut global = Global::undefined(name);
            global.def = Definition::LinkerDefined;
            global
        })
        .collect();
    let resolution = empty_resolution(keys.keys(), globals);
    let exports: Vec<_> = (0..names.len()).map(GlobalId::from_usize_unchecked).collect();
    let flags = ImportFlags::Sparse(Default::default());
    for style in [HashStyle::Both, HashStyle::Sysv] {
        let metadata = bald_test_support_dyn_info::build(&resolution, &[], &flags, &exports, style);
        assert_eq!(metadata.dynsyms.len(), names.len());
        assert_eq!(metadata.dynsym_hashes.len(), names.len());
        for (index, global) in metadata.dynsyms.iter().enumerate() {
            let name = &names[global.index()];
            let start = metadata.dynsym_name_offs[index].index();
            assert_eq!(&metadata.dynstr[start..start + name.len()], name);
            assert_eq!(metadata.dynstr[start + name.len()], 0);
            let expected = bald_layout_dyn_common::dynamic_symbol_hashes(name, style);
            assert_eq!(metadata.dynsym_hashes[index], expected.into());
        }
    }
}
