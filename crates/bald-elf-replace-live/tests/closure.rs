use bald_elf_replace_object::{Group, Object, empty};
use bald_elf_types::SHF_LINK_ORDER;

#[test]
fn closure_follows_groups_and_reverse_link_order_transitively() {
    let mut object = bald_test_support_par::par(|par| Object::parse(par, empty())).unwrap();
    object.elf.sections = vec![bald_elf_replace_elf::Section::default(); 6];
    object.elf.sections[3].flags = SHF_LINK_ORDER;
    object.elf.sections[3].link = 2;
    object.elf.sections[4].flags = SHF_LINK_ORDER;
    object.elf.sections[4].link = 3;
    object.groups = vec![Group { signature: b"g", comdat: true, members: vec![1, 2] }];
    object.group_of = vec![None, Some(0), Some(0), None, None, None];
    object.relocations = vec![None; 6];
    assert_eq!(
        bald_test_support_par::par(|par| bald_elf_replace_live::live(par, &object, [1], &|_| false, &|_| true)),
        [false, true, true, true, true, false]
    );
    assert_eq!(
        bald_test_support_par::par(|par| bald_elf_replace_live::live(par, &object, [1], &|i| i == 3, &|_| true)),
        [false, true, true, false, false, false]
    );
}
