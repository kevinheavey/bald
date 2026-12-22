use bald_address_domains::FileOffset;
use bald_elf_types::Arch;
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::{DynsymMap, PltSections};
use bald_output_dyn_tables::plt::{PltLayout, write};
use bald_parallel_write::image::ImageMut;
use std::io::Write;

fn section(i: u64, mask: u8) -> OutputSection {
    let omitted = mask & (1 << i) != 0;
    OutputSection {
        name: Box::default(),
        flags: 0,
        sh_type: if omitted { 8 } else { 1 },
        script_command: None,
        align: 8,
        size: if omitted { 0x100000 } else { 161 },
        entsize: 0,
        addr: 0x1000 + i * 0x4000,
        lma: Default::default(),
        offset: FileOffset::new(if omitted { 0x800000 } else { 32 + 192 * i }),
        rank: 0,
        mbind_node: 0,
        inputs: Default::default(),
        script_name_primary: false,
        backend_metadata: Default::default(),
        script_input_policy: Default::default(),
    }
}

fn main() {
    let id = OutputSectionId::from_u32;
    let globals = [GlobalId::from_u32(3), GlobalId::from_u32(1), GlobalId::from_u32(4)];
    let mut map = DynsymMap::default();
    for (g, s) in globals.into_iter().zip([7, 5, 257]) {
        map.insert(g, DynamicSymbolId::from_u32(s));
    }
    let mut out = std::io::stdout().lock();
    for (ibt, header_size, entry_size) in [(false, 48, 32), (false, 32, 16), (true, 32, 16)] {
        for [g, r] in [[1, 2], [0, 2], [1, 0], [1, 1], [0, 0]] {
            for mask in 0..8 {
                for count in [0, 1, 3] {
                    for marked in [false, true] {
                        let secs = (0..4).map(|i| section(i, mask)).collect::<Vec<_>>();
                        let sections = PltSections {
                            lazy: None,
                            code: id(0),
                            got: id(g),
                            relocations: id(r),
                            header_size,
                            entry_size,
                            ibt,
                            header_ibt: false,
                            pac: false,
                            retpoline: !ibt,
                            thumb: false,
                            tlsdesc: false,
                        };
                        let layout = PltLayout {
                            sections: Some(sections),
                            reserved_got_plt: None,
                            dynamic_sec: id(3),
                            symbols: &globals[..count],
                            dynsym_map: &map,
                            got_addr: 0,
                            mark_plt: marked,
                            tlsdesc_got: 0,
                            ppc64_power10_stubs: false,
                            canonical_plts: None,
                            lld: false,
                            thunk_targets: &[],
                        };
                        let mut bytes = (0..608).map(|i| (i * 37 + 71) as u8).collect::<Vec<_>>();
                        write(&mut ImageMut::new(&mut bytes), Arch::X86_64, &secs, true, layout).unwrap();
                        out.write_all(&bytes).unwrap();
                        if g == 1 && r == 2 && (1..7).contains(&mask) {
                            let mut truncated = [0x9b; 48];
                            let err = write(&mut ImageMut::new(&mut truncated), Arch::X86_64, &secs, true, layout)
                                .unwrap_err();
                            assert!(err.to_string().contains("synthetic PLT output range is invalid"));
                            assert_eq!(truncated, [0x9b; 48]);
                        }
                    }
                }
            }
        }
    }
}
