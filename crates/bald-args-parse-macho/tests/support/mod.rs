use bald_args_macho::MachoArgs;
use bald_args_state::{CommonState, ElfLinkState};

pub fn parse(args: &[&str]) -> anyhow::Result<MachoArgs> {
    let mut common = CommonState::default();
    let mut elf_link = ElfLinkState::default();
    let mut macho = MachoArgs::default();
    let mut versions = bald_args_parse_macho::dylib_versions::DylibVersions::default();
    let mut argv = args.iter().copied();
    while let Some(arg) = argv.next() {
        assert!(
            versions.take_option(arg, &mut argv)
                || bald_args_parse_macho::handle(
                    arg,
                    &mut argv,
                    bald_args_parse_macho::State { common: &mut common, elf_link: &mut elf_link, macho: &mut macho },
                )?
        );
    }
    versions.finish(&mut macho, common.mode)?;
    bald_args_parse_macho::finish_order(&mut common, &mut macho)?;
    Ok(macho)
}
