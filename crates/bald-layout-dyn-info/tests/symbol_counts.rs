mod support;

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
    let mut metadata = support::build(&resolution, &[], &ImportFlags::Sparse(Default::default()), &[], HashStyle::Gnu);
    let index = DynamicSymbolId::from_u32;
    let name = DynStringOffset::from_usize_unchecked(0);
    assert_eq!(metadata.dynsym_len(), 1);
    metadata.dynsyms.push(GlobalId::from_u32(0));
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
