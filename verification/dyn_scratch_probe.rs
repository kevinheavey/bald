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
        size: if omitted { 0x100000 } else { 97 },
        entsize: 0,
        addr: 0x1000 + i * 0x4000,
        lma: Default::default(),
        offset: FileOffset::new(if omitted { 0x800000 } else { 32 + 128 * i }),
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
    // The split writer also needs coverage for omitted streams, even
    // when the GNU script validator refuses the layout before emission.
    for (split, g, r) in [(false, 1, 2), (false, 0, 2), (false, 1, 0), (false, 1, 1), (false, 0, 0), (true, 1, 2)] {
        let dynamic = if split { 4 } else { 3 };
        for mask in 0..(1 << dynamic) {
            for count in [0, 1, 3] {
                for marked in [false, true] {
                    let secs = (0..=dynamic).map(|i| section(u64::from(i), mask)).collect::<Vec<_>>();
                    let sections = PltSections {
                        lazy: split.then(|| id(0)),
                        code: id(if split { 3 } else { 0 }),
                        got: id(g),
                        relocations: id(r),
                        header_size: 16,
                        entry_size: 16,
                        ibt: split,
                        header_ibt: false,
                        pac: false,
                        retpoline: false,
                        thumb: false,
                        tlsdesc: false,
                    };
                    let layout = PltLayout {
                        sections: Some(sections),
                        reserved_got_plt: None,
                        dynamic_sec: id(dynamic),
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
                    let mut bytes = (0..32 + 128 * dynamic).map(|i| (i * 37 + 71) as u8).collect::<Vec<_>>();
                    write(&mut ImageMut::new(&mut bytes), Arch::X86_64, &secs, true, layout).unwrap();
                    out.write_all(&bytes).unwrap();
                    if !split && g == 1 && r == 2 && (1..7).contains(&mask) {
                        let mut truncated = [0x9b; 48];
                        let err =
                            write(&mut ImageMut::new(&mut truncated), Arch::X86_64, &secs, true, layout).unwrap_err();
                        assert!(err.to_string().contains("synthetic PLT output range is invalid"));
                        assert_eq!(truncated, [0x9b; 48]);
                    }
                }
            }
        }
    }
}
