use bald_elf_types::Arch;
use bald_got_key::GotTarget;
use bald_input_types::{FileId, GlobalId, SymbolId};
use bald_iplt_table::IpltTable;
use bald_layout_ifunc_aliases::{mark_stubs, resolver_got, retain_direct, share_stubs};
use rustc_hash::FxHashSet;

fn global(index: u32) -> GotTarget {
    GotTarget::global(GlobalId::from_u32(index))
}

/// The canonical names if code uses `used` directly.
fn shared(iplt: &IpltTable, used: &[GotTarget], names: &[GotTarget]) -> FxHashSet<GotTarget> {
    let (mut stubs, mut canonical) = (vec![false; iplt.keys.len()], FxHashSet::default());
    mark_stubs(iplt, used, &mut stubs);
    share_stubs(iplt, names, &stubs, &mut canonical);
    canonical
}

#[test]
fn the_names_of_one_ifunc_share_the_stub_that_any_of_them_needs() {
    let (base, unrelated) = (global(0), global(2));
    let alias = GotTarget::local(FileId::from_u32(0), SymbolId::from_u32(1));
    for used in [&[base][..], &[alias], &[base, alias], &[alias, base]] {
        let mut iplt = IpltTable::default();
        assert!(iplt.try_add(base) && iplt.try_add(unrelated));
        iplt.slots.insert(alias, iplt.slots[&base]);
        let before = (iplt.slots.clone(), iplt.keys.clone());
        let direct = shared(&iplt, used, &[base, unrelated, alias]);
        retain_direct(&mut iplt, direct);
        assert!(iplt.canonical == [base, alias].into_iter().collect());
        assert!((iplt.slots, iplt.keys) == before);
    }
}

#[test]
fn ifuncs_without_a_direct_reference_keep_their_resolver_result() {
    let groups = [[global(0), global(1)], [global(2), global(3)]];
    let mut iplt = IpltTable::default();
    for [first, second] in groups {
        assert!(iplt.try_add(first));
        iplt.slots.insert(second, iplt.slots[&first]);
    }
    let direct = shared(&iplt, &[groups[1][1]], groups.as_flattened());
    assert!(direct == groups[1].into_iter().collect());
}

#[test]
fn absent_direct_demands_preserve_facts_and_allocate_no_canonical_table() {
    let mut empty = IpltTable::default();
    retain_direct(&mut empty, Default::default());
    assert_eq!(empty.canonical.capacity(), 0);
    let mut populated = IpltTable::default();
    assert!(populated.try_add(global(0)));
    populated.canonical.insert(global(0));
    let before = (populated.slots.clone(), populated.keys.clone(), populated.canonical.clone());
    retain_direct(&mut populated, Default::default());
    assert!((populated.slots, populated.keys, populated.canonical) == before);
}

#[test]
fn fixed_x64_resolver_got_depends_on_gnu_canonical_demand_not_pic_codegen() {
    assert!(resolver_got(Arch::X86_64, false, false, false));
    assert!(!resolver_got(Arch::X86_64, false, false, true));
    // LLD's canonical symbols have already been excluded by `is_ifunc`.
    for pic in [false, true] {
        assert!(resolver_got(Arch::X86_64, true, pic, false));
        assert!(resolver_got(Arch::X86_64, false, pic, false));
    }
    assert!(!resolver_got(Arch::X86, false, false, false));
    for arch in [Arch::Aarch64, Arch::Riscv32, Arch::Riscv64] {
        assert!(resolver_got(arch, true, false, false));
        assert!(resolver_got(arch, false, false, false));
        assert!(!resolver_got(arch, false, false, true));
    }
}
