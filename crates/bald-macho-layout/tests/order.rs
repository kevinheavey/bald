use bald_macho_core::{Arch, HeaderOptions, OutSec, OutputMode};
use bald_macho_layout::{ImageLayout, LayoutOptions, LayoutRequest, layout};
use bald_macho_section_renames::Routing;
use bald_macho_types::{S_ATTR_PURE_INSTRUCTIONS, S_THREAD_LOCAL_REGULAR, S_THREAD_LOCAL_ZEROFILL, S_ZEROFILL};
use std::path::Path;
fn section(name: &str, flags: u32, text: bool) -> OutSec {
    OutSec {
        segname: if text { "__TEXT" } else { "__DATA" }.into(),
        sectname: name.into(),
        flags,
        align_pow2: 3,
        extent: 8u64.into(),
        addr: 0,
        offset: 0,
        zerofill: matches!(flags, S_THREAD_LOCAL_ZEROFILL | S_ZEROFILL),
        reserved1: 0,
        reserved2: 0,
        parts: Vec::new(),
    }
}
// Production routes input names before merging them into output sections.
// Layout receives these names and must not apply a second rename.
fn routed_dylib(mut sections: Vec<OutSec>, header: &HeaderOptions, arch: Arch) -> Vec<OutSec> {
    let routing = Routing::new(header).unwrap();
    for section in &mut sections {
        let (segment, name) = routing.input(&section.segname, &section.sectname);
        let names = (segment.to_owned(), name.to_owned());
        section.segname = names.0;
        section.sectname = names.1;
    }
    run(sections, header, arch, OutputMode::Dylib).1
}
fn layout_options<'a>(header: &'a HeaderOptions<'a>) -> LayoutOptions<'a> {
    LayoutOptions {
        sectalign: &[],
        install_name: None,
        chained_fixups: false,
        init_routine: false,
        rpaths: &[],
        headerpad: None,
        headerpad_max: false,
        header,
        segments: &[],
        bounded: &[],
        platform_version: (1, 0x000b_0000, 0),
    }
}
fn run(mut sections: Vec<OutSec>, header: &HeaderOptions, arch: Arch, mode: OutputMode) -> (ImageLayout, Vec<OutSec>) {
    let plan = layout(LayoutRequest {
        output: Path::new("out"),
        options: layout_options(header),
        objects: &[],
        dylibs: &[],
        out_secs: &mut sections,
        arch,
        page: arch.page(),
        mode,
    })
    .unwrap();
    (plan, sections)
}
#[test]
fn section_order_keeps_equal_keys_tls_groups_and_incremental_selectors() {
    let sections = vec![
        section("__z", S_ATTR_PURE_INSTRUCTIONS, true),
        section("__a", S_ATTR_PURE_INSTRUCTIONS, true),
        section("__x", 0, true),
        section("__a", S_ATTR_PURE_INSTRUCTIONS, true),
        section("__data", 0, false),
        section("__objc_selrefs", 0, false),
        section("__data", 0, false),
        section("__thread_data", S_THREAD_LOCAL_REGULAR, false),
        section("__thread_bss", S_THREAD_LOCAL_ZEROFILL, false),
        section("__aaa", 0, false),
        section("__bss", S_ZEROFILL, false),
        section("__datb", 0, false),
    ];
    for incremental in [false, true] {
        for arch in [Arch::X86_64, Arch::Arm64] {
            for mode in [OutputMode::StaticExecutable, OutputMode::Dylib] {
                let header = HeaderOptions { incremental, ..HeaderOptions::default() };
                let expected = run(sections.clone(), &header, arch, mode);
                assert_eq!(expected.0.text_out.iter().map(|id| id.index()).collect::<Vec<_>>(), [0, 1, 3, 2]);
                let data = if incremental { [4, 6, 5, 9, 11, 7, 8, 10] } else { [4, 5, 6, 9, 11, 7, 8, 10] };
                assert_eq!(expected.0.data_out.iter().map(|id| id.index()).collect::<Vec<_>>(), data);
            }
        }
    }
}
#[test]
fn utf8_names_keep_input_and_stable_tie_order() {
    let sections = vec![
        section("__aé", S_ATTR_PURE_INSTRUCTIONS, true),
        section("__az", S_ATTR_PURE_INSTRUCTIONS, true),
        section("__aé", S_ATTR_PURE_INSTRUCTIONS, true),
    ];
    let result = run(sections, &HeaderOptions::default(), Arch::Arm64, OutputMode::StaticExecutable);
    assert_eq!(result.0.text_out.iter().map(|id| id.index()).collect::<Vec<_>>(), [0, 1, 2]);
}

#[test]
fn section_then_segment_rename_accepts_an_absent_source() {
    for arch in [Arch::Arm64, Arch::X86_64] {
        for reverse in [false, true] {
            let renames = [("__absent".into(), "__CUSTOM".into()), ("__DATA".into(), "__CUSTOM".into())];
            let header = HeaderOptions {
                section_renames: &[["__DATA".into(), "__original".into(), "__CUSTOM".into(), "__final".into()]],
                segment_renames: if reverse { &renames } else { &renames[1..] },
                ..HeaderOptions::default()
            };
            let mut empty = section("__data", 0, false);
            empty.extent = 0u64.into();
            let sections = routed_dylib(vec![section("__original", 0, false), empty], &header, arch);
            assert_eq!(sections[0].segname, "__CUSTOM");
            assert_eq!(sections[0].sectname, "__final");
        }
    }
}

#[test]
fn explicit_section_placement_overrides_automatic_const_data() {
    let place = |name: &str, target: &str| {
        let header = HeaderOptions {
            data_const: Some(true),
            section_renames: &[["__DATA".into(), name.into(), "__DATA".into(), target.into()]],
            ..HeaderOptions::default()
        };
        routed_dylib(vec![section(name, 0, false)], &header, Arch::Arm64)
    };
    // A distinct target proves the explicit placement was applied.
    for name in ["__const", "__original"] {
        let sections = place(name, "__placed");
        assert_eq!(sections[0].segname, "__DATA");
        assert_eq!(sections[0].sectname, "__placed");
    }
    let sections = place("__original", "__const");
    assert_eq!(sections[0].segname, "__DATA");
}

#[test]
fn thread_variable_descriptors_have_pointer_alignment() {
    use bald_macho_types::S_THREAD_LOCAL_VARIABLES;
    for arch in [Arch::Arm64, Arch::X86_64] {
        for alignment in [0, 1, 3, 5] {
            let mut data = section("__data", 0, false);
            data.align_pow2 = 0;
            data.extent = 1u64.into();
            let mut descriptor = section("__thread_vars", S_THREAD_LOCAL_VARIABLES, false);
            descriptor.align_pow2 = alignment;
            descriptor.extent = 24u64.into();
            let sections = vec![data, descriptor];
            let header = HeaderOptions::default();
            let fresh = run(sections.clone(), &header, arch, OutputMode::Dylib);
            let descriptor = &fresh.1[1];
            assert_eq!(descriptor.align_pow2, alignment.max(3));
            assert_eq!(descriptor.addr % 8, 0);
            assert_eq!(descriptor.offset % 8, 0);
            assert!(descriptor.addr > fresh.1[0].addr);
        }
    }
}
