use bald_elf_types::Arch;
use bald_output_program_headers::{ElfHeaderLayout, write_elf_headers};

fn layout(arch: Arch, output_machine: u16) -> ElfHeaderLayout<'static> {
    ElfHeaderLayout {
        paged: true,
        arch,
        output_machine,
        osabi: 0,
        abi_version: 0,
        lld: false,
        pie: false,
        gnu_pie_executable: false,
        entry_addr: 0x1234,
        e_flags: 42,
        phnum: 0,
        spare_program_headers: 0,
        script_phdrs: Some(&[]),
        dynamic: None,
        base: 0,
        outsecs: &[],
        segments: &[],
        load_align: 0x1000,
        phdr: false,
        relro: None,
        gnu_property_sec: None,
        note_segments: &[],
        eh_hdr_sec: None,
        sframe_sec: None,
        tls: None,
        stack_exec: false,
        s390_pgste: false,
        openbsd_nobtcfi: false,
        openbsd_wxneeded: false,
        gnu_stack: None,
    }
}

#[test]
fn generic_machine_header_preserves_relocation_architecture_shape() {
    for arch in [Arch::X86, Arch::X86_64, Arch::ArmBe, Arch::S390x] {
        for output_machine in [0, arch.e_machine()] {
            let mut bytes = vec![0; 256];
            let layout = layout(arch, output_machine);
            bald_test_support_par::par(|par| write_elf_headers(par, &mut bytes, layout, 0, 0)).unwrap();
            assert_eq!(bytes[4], if arch.is_32bit() { 1 } else { 2 });
            assert_eq!(bytes[5], if arch.big_endian() { 2 } else { 1 });
            let machine = [bytes[18], bytes[19]];
            assert_eq!(
                if arch.big_endian() { u16::from_be_bytes(machine) } else { u16::from_le_bytes(machine) },
                output_machine
            );
            assert_eq!(layout.arch, arch);
        }
    }
}

#[test]
fn fixed_pie_uses_all_load_segments_in_the_header_table() {
    use bald_elf_abi::Phdr;
    use bytemuck::Zeroable;
    for arch in [Arch::X86, Arch::X86_64, Arch::ArmBe, Arch::S390x] {
        for (shared, pie, lld) in
            [(false, true, false), (false, true, true), (true, false, false), (false, false, false)]
        {
            for a in [(1, 0), (1, 0x400000), (4, 0)] {
                for b in [(1, 0), (1, 0x800000), (4, 0)] {
                    let phdrs = [a, b].map(|(p_type, p_vaddr)| Phdr { p_type, p_vaddr, ..Phdr::zeroed() });
                    let header = ElfHeaderLayout {
                        lld,
                        pie: shared || pie,
                        gnu_pie_executable: pie && !lld,
                        phnum: 2,
                        script_phdrs: Some(&phdrs),
                        ..layout(arch, arch.e_machine())
                    };
                    let mut bytes = [0; 240];
                    bald_test_support_par::par(|par| write_elf_headers(par, &mut bytes, header, 0, 0)).unwrap();
                    let kind = [bytes[16], bytes[17]];
                    let kind = if arch.big_endian() { u16::from_be_bytes(kind) } else { u16::from_le_bytes(kind) };
                    let fixed = pie && !lld && [a, b].iter().any(|p| p.0 == 1) && ![a, b].contains(&(1, 0));
                    assert_eq!(kind, if shared || pie && !fixed { 3 } else { 2 });
                }
            }
        }
    }
}

#[test]
fn the_abi_version_and_the_pgste_request_reach_the_header() {
    for lld in [false, true] {
        let arch = Arch::S390x;
        let header = ElfHeaderLayout {
            lld,
            abi_version: 7,
            phnum: 1,
            script_phdrs: None,
            s390_pgste: true,
            ..layout(arch, arch.e_machine())
        };
        let mut bytes = [0; 120];
        bald_test_support_par::par(|par| write_elf_headers(par, &mut bytes, header, 0, 0)).unwrap();
        assert_eq!(bytes[7..9], [0, 7]);
        // PT_S390_PGSTE, without flags.
        assert_eq!(bytes[64..72], [0x70, 0, 0, 0, 0, 0, 0, 0]);
    }
}
