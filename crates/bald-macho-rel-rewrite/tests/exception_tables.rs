//! Exception tables that nothing in a `-r` output refers to any more.
use bald_macho_core::Arch;
use bald_macho_ids::InputSectionId;
use bald_macho_input::MachoObject;
use bald_macho_rel_rewrite::reachability::plan;
use bald_macho_section_name::SectionName;
use bald_macho_types::{N_EXT, N_FUN, N_SECT, Nlist64};
use rustc_hash::FxHashMap;

/// Takes minutes with a scan of the symbols for each table.
#[test]
fn unreferenced_exception_tables_go_unless_exported() {
    let tables = 100_000;
    let mut object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
    object.sections = (0..tables)
        .map(|index| bald_macho_input::MachoSection {
            segname: SectionName::literal("__TEXT"),
            sectname: SectionName::literal("__gcc_except_tab"),
            addr: 4 * index,
            size: 4,
            offset: 0,
            align_pow2: 2,
            alignment_offset: 0,
            flags: 0,
            input_section: InputSectionId::from_usize_unchecked(0),
            relocs: Vec::new(),
            extras: None,
        })
        .collect();
    // Beside its local name, a table may have a stab, an external name or an undefined one.
    for index in 0..tables {
        for n_type in [N_SECT, [N_FUN | N_EXT, N_SECT | N_EXT, N_EXT][index as usize % 3]] {
            object.symbols.push(Nlist64 { n_strx: 0, n_type, n_sect: 1, n_desc: 0, n_value: 4 * index });
            object.sym_sect.push(InputSectionId::from_usize_unchecked(index as usize));
        }
    }
    let mut objects = [object];
    let live = bald_test_support_par::par(|par| plan(par, &mut objects, Arch::Arm64, &[], FxHashMap::default()));
    assert!(live.dropped[0].iter().enumerate().all(|(index, &dropped)| dropped == (index % 3 != 1)));
}
