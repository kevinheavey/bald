//! The proofs cover the `-z` words. These check that the link receives what they asked for.
use bald_args_build_elf::{ElfBuildStates, build_elf_args};
use bald_args_elf::{ElfArgs, OutputKind};
use bald_args_state::ElfLinkState;
use bald_args_values::handle_z_with_warning;

fn build(words: &[&str], lld: bool) -> ElfArgs {
    let mut elf_link = ElfLinkState::default();
    for word in words {
        handle_z_with_warning(word, &mut elf_link.z, lld, |_| panic!("{word} was ignored")).unwrap();
    }
    let states = ElfBuildStates {
        lld,
        elf_link,
        build_id: None,
        elf_layout: Default::default(),
        elf_dynamic: Default::default(),
        diagnostics: Default::default(),
        script: Default::default(),
        optimization: Default::default(),
    };
    build_elf_args(states, (OutputKind::Executable, false), None, 0, (false, false), false, false).unwrap()
}

#[test]
fn loader_flags_reach_the_link() {
    let args = build(&["global", "nodelete", "origin", "unique", "now"], false);
    let flags = &args.linking.z_flags;
    assert_eq!((flags.dt_flags, flags.dt_flags_1, flags.gnu_flags_1, args.layout.now), (1, 0x8a, 1, true));
    let args = build(&["unique", "nounique", "now", "lazy"], false);
    assert_eq!((args.linking.z_flags.gnu_flags_1, args.layout.now), (0, false));
}

#[test]
fn stack_requests_reach_the_link() {
    for lld in [false, true] {
        let args = build(&["noexecstack", "stack-size=4096", "nognustack"], lld);
        let flags = &args.linking.z_flags;
        assert_eq!((args.layout.execstack, flags.stack_size, flags.nognustack), (Some(false), Some(4096), true));
        let args = build(&["execstack-if-needed", "noexecstack"], lld);
        assert_eq!((args.layout.execstack, args.linking.z_flags.execstack_if_needed), (None, true));
        assert_eq!(build(&["execstack-if-needed", "execstack"], lld).layout.execstack, Some(true));
    }
}

#[test]
fn gnu_ld_reads_a_signed_stack_size() {
    let parse = |lld| handle_z_with_warning("stack-size=0x8000000000000000", &mut Default::default(), lld, |_| {});
    assert_eq!(parse(false).unwrap_err().to_string(), "-z 'stack-size=0x8000000000000000': bad value");
    assert!(parse(true).is_ok());
}
