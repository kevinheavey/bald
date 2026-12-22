use bald_elf_arch_dynamic::{r_abs64, typed_relative_site};
use bald_elf_types::Arch;
use bald_layout_merge_types::OutputSection;
use bald_reloc::{RelativeRecord, got_address_site, loader_type_site, relative_record, relr_word_site};
use bald_reloc_scan::{module_tls_word, nopie_weak_words, tp_word};
use std::io::Write;

// PRIVATE_WRITERS

fn main() {
    // x32 is outside the 21-target matrix. Check the narrowing boundary
    // and ensure a nonzero addend cannot widen an actual four-byte field.
    for addend in [i64::MIN, -1, 0, 1, i64::MAX] {
        let wide = symbolic_site_type(Arch::X32, bald_elf_types::R_X86_64_64, addend);
        assert_eq!(wide, if addend == 0 { 10 } else { 1 });
        assert_eq!(symbolic_site_type(Arch::X32, bald_elf_types::R_X86_64_32, addend), 10);
    }
    let mut results = Vec::new();
    for a in [
        Arch::X86_64,
        Arch::X86,
        Arch::Aarch64,
        Arch::Aarch64Be,
        Arch::Arm,
        Arch::ArmBe,
        Arch::Riscv64,
        Arch::Riscv64Be,
        Arch::Riscv32,
        Arch::Riscv32Be,
        Arch::Sh4,
        Arch::Sh4Be,
        Arch::S390x,
        Arch::LoongArch64,
        Arch::LoongArch32,
        Arch::Ppc64,
        Arch::Ppc64Be,
        Arch::Ppc64V1,
        Arch::Ppc32,
        Arch::Sparc64,
        Arch::M68k,
    ] {
        for lld in [false, true] {
            for i in 0..8 {
                let mut output = OutputSection {
                    name: Box::default(),
                    flags: 0,
                    sh_type: 1,
                    script_command: None,
                    align: 8,
                    size: 64,
                    entsize: 0,
                    addr: 0x1000,
                    lma: Default::default(),
                    offset: Default::default(),
                    rank: 0,
                    mbind_node: 0,
                    inputs: Default::default(),
                    script_name_primary: false,
                    backend_metadata: Default::default(),
                    script_input_policy: Default::default(),
                };
                if i == 2 {
                    output.script_input_policy.set_subalign(Some(1));
                }
                let addr = 0x1000 + i;
                for k in (0..256).chain([257, 1027, 0xffffffff, 0x81234503, 0x80000017]) {
                    let flags = [
                        loader_type_site(a, k),
                        typed_relative_site(a, lld, k),
                        got_address_site(a, k),
                        tp_word(a, k),
                        module_tls_word(a, k),
                        relr_word_site(a, k),
                        nopie_weak_words(a, lld),
                        bald_got_types::tls::own_module_dynamic(a, lld, i == 1, i & 2 != 0),
                    ];
                    results.push(flags.iter().fold(0u8, |n, b| (n << 1) | u8::from(*b)));
                    let route = relative_record(a, lld, k, (&output, 8), (i, addr), true);
                    results.push(match route {
                        RelativeRecord::Typed => 0,
                        RelativeRecord::Wide => panic!("unexpected x32 relocation on {a:?}"),
                        RelativeRecord::Unaligned => 1,
                        RelativeRecord::Ordinary => 2,
                        RelativeRecord::Packed => 3,
                    });
                    let symbolic = symbolic_site_type(a, k, i as i64 - 4);
                    results.extend_from_slice(&unaligned_type(a, lld, addr, symbolic).to_le_bytes());
                    results.extend_from_slice(&unaligned_type(a, lld, addr, k).to_le_bytes());
                }
            }
        }
    }
    std::io::stdout().write_all(&results).unwrap();
}
