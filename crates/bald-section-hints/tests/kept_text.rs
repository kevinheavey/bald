#![cfg(kani)]

use bald_elf_abi::Shdr;
use bald_elf_types::{EM_X86_64, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS};
use bald_layout_bin_names::{OrphanNaming, default_orphan_name};
use bald_section_hints::{Hinted, hint};

#[kani::proof]
#[kani::unwind(20)]
#[kani::stub(bald_layout_bin_names::is_crt_list_file, unexpected_legacy_input)]
fn kept_text_sections_agree_with_parse_time_hints() {
    check(*b".text.____________", b".text");
}

#[kani::proof]
#[kani::unwind(20)]
#[kani::stub(bald_layout_bin_names::is_crt_list_file, unexpected_legacy_input)]
fn kept_large_text_sections_agree_with_parse_time_hints() {
    check(*b".ltext.____________", b".ltext");
}

// Looking up a legacy constructor-list filename on a text-section path is an error.
#[allow(dead_code, reason = "used by Kani stubbing")]
fn unexpected_legacy_input(_: &str) -> bool {
    panic!("unexpected legacy constructor section")
}

fn check<const N: usize>(mut bytes: [u8; N], base: &[u8]) {
    // The first component after .text or .ltext controls the output.
    let suffix: [u8; 12] = kani::any();
    let len = usize::from(kani::any_where(|n: &u8| *n <= 12));
    let (keep, bare, large_flag): (bool, bool, bool) = kani::any();
    let start = N - suffix.len();
    bytes[start..].copy_from_slice(&suffix);
    let name = &bytes[..if bare { start - 1 } else { start + len }];

    let component_len = suffix[..len].iter().position(|&byte| byte == b'.').unwrap_or(len);
    let component = &suffix[..component_len];
    let kept =
        keep && !bare && matches!(component, b"hot" | b"unknown" | b"unlikely" | b"startup" | b"exit" | b"split");
    let expected = if kept { &name[..start + component_len] } else { base };

    let full = default_orphan_name("a.o", EM_X86_64, name, OrphanNaming::of(keep, None, true));
    assert!(full == expected);
    let header = Shdr {
        sh_type: SHT_PROGBITS,
        sh_flags: SHF_ALLOC | SHF_EXECINSTR | if large_flag { 0x1000_0000 } else { 0 },
        ..bytemuck::Zeroable::zeroed()
    };
    let cached = Hinted::of(hint(&header, name, EM_X86_64, "a.o", keep));
    if let Some(result) = cached {
        assert!(result.output == expected);
        assert!(result.alloc && result.tls == 0);
    }
    kani::cover!(kept && component_len < len && cached.is_none());
    kani::cover!(keep && component == b"hotter" && cached.is_some());
}
