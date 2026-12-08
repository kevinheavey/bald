//! A cached disconnected-component proof must never admit an additional
//! allocated section that can participate in collection.
#![cfg(kani)]

use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS, STB_GLOBAL, STT_FUNC};
use bald_input_facts::symbol_features::standalone_function;

#[kani::proof]
#[kani::unwind(12)]
fn standalone_function_rejects_another_contribution() {
    let mut text = Shdr {
        sh_name: 1,
        sh_type: SHT_PROGBITS,
        sh_flags: SHF_ALLOC | SHF_EXECINSTR,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 8,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    };
    let null = Shdr { sh_name: 0, sh_type: 0, sh_flags: 0, sh_size: 0, ..text };
    let extra = Shdr { sh_name: 2, sh_type: kani::any(), sh_flags: kani::any(), sh_size: kani::any(), ..null };
    text.sh_flags = kani::any();
    let names = |_, s: &Shdr| match s.sh_name {
        1 => &b".text.f"[..],
        2 => b".data.extra",
        _ => b"",
    };
    let symbol = Sym { st_name: 0, st_info: kani::any(), st_other: kani::any(), st_shndx: 1, st_value: 0, st_size: 8 };
    let spelling = if kani::any() { &b"f@@V"[..] } else { b"f" };
    let accepted = standalone_function(&symbol, spelling, &[null, text, extra], names);
    if accepted {
        assert_eq!(symbol.st_info, STB_GLOBAL << 4 | STT_FUNC);
        assert_eq!(symbol.st_other, 0);
        assert_eq!(spelling, b"f");
        assert!(text.sh_flags == SHF_ALLOC | SHF_EXECINSTR);
        assert_eq!(extra.sh_flags & SHF_ALLOC, 0);
    }
    kani::cover!(accepted, "ordinary standalone function certified");
    kani::cover!(!accepted && extra.sh_flags == SHF_ALLOC && extra.sh_size != 0, "additional live storage excluded");
}
