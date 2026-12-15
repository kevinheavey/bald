#![cfg(kani)]

pub mod backtrace;

use bald_args_build_elf::{ElfBuildStates, build_elf_args};
use bald_args_elf::OutputKind;
use bald_args_state::{ElfLinkState, ZOptions};
use bald_args_values::{handle_z_with_warning, lld_ignores_z};

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::unwind(32)]
fn a_loader_keyword_changes_only_its_requested_bits() {
    let mut z = ZOptions::default();
    assert_eq!((z.flags.dt_flags, z.flags.dt_flags_1, z.flags.gnu_flags_1, z.now), (0, 0, 0, false));
    let (old, modern, extensions, now): (u64, u64, u64, bool) = kani::any();
    (z.flags.dt_flags, z.flags.dt_flags_1, z.flags.gnu_flags_1, z.now) = (old, modern, extensions, now);
    let lld: bool = kani::any();
    let index = kani::any_where(|i: &u8| *i < 14);
    // ABI values are independent of the constants the keyword parser uses.
    let mut apply = |word: &str, gnu_only: bool, flags: u64, flags1: u64, gnu_flags: u64, bind: bool| {
        assert_eq!(lld_ignores_z(word), gnu_only);
        if lld && gnu_only {
            return;
        }
        let mut warned = false;
        let result = handle_z_with_warning(word, &mut z, lld, |_| warned = true);
        assert!(result.is_ok() && !warned);
        assert_eq!(z.flags.dt_flags, old | flags);
        assert_eq!(z.flags.dt_flags_1, modern | flags1);
        assert_eq!(z.flags.gnu_flags_1, gnu_flags);
        assert_eq!(z.now, bind);
    };
    match index {
        0 => apply("now", false, 0, 0, extensions, true),
        1 => apply("lazy", false, 0, 0, extensions, false),
        2 => apply("global", false, 0, 0x02, extensions, now),
        3 => apply("globalaudit", true, 0, 0x0100_0000, extensions, now),
        4 => apply("unique", true, 0, 0, extensions | 1, now),
        5 => apply("nounique", true, 0, 0, extensions & !1, now),
        6 => apply("initfirst", false, 0, 0x20, extensions, now),
        7 => apply("interpose", false, 0, 0x400, extensions, now),
        8 => apply("loadfltr", true, 0, 0x10, extensions, now),
        9 => apply("nodefaultlib", false, 0, 0x800, extensions, now),
        10 => apply("nodelete", false, 0, 0x08, extensions, now),
        11 => apply("nodlopen", false, 0, 0x40, extensions, now),
        12 => apply("nodump", true, 0, 0x1000, extensions, now),
        13 => apply("origin", false, 1, 0x80, extensions, now),
        _ => unreachable!(),
    }
    let request = (z.flags.dt_flags, z.flags.dt_flags_1, z.flags.gnu_flags_1, z.now);
    let kind = match kani::any::<u8>() & 3 {
        0 => OutputKind::Executable,
        1 => OutputKind::Shared,
        2 => OutputKind::Pie,
        _ => OutputKind::Relocatable,
    };
    let states = ElfBuildStates {
        elf_link: ElfLinkState { z, ..Default::default() },
        lld,
        build_id: None,
        elf_layout: Default::default(),
        elf_dynamic: Default::default(),
        diagnostics: Default::default(),
        script: Default::default(),
        optimization: Default::default(),
    };
    let args = build_elf_args(states, (kind, false), None, 0, (false, false), false, false).unwrap();
    let flags = &args.linking.z_flags;
    assert_eq!((flags.dt_flags, flags.dt_flags_1, flags.gnu_flags_1, args.layout.now), request);
    assert!(args.output_kind == kind);
    kani::cover!(index == 5 && !lld && extensions & 1 != 0 && flags.gnu_flags_1 & 1 == 0);
    kani::cover!(index == 13 && modern & 0x80 == 0 && old & 1 == 0 && flags.dt_flags & 1 != 0);
}
