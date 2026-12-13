use bald_args_common::CommonArgs;
use bald_args_elf::ElfArgs;
use bald_args_macho::MachoArgs;
use bald_args_pe::PeArgs;

/// Parsed linker arguments, separated by ownership and output format.
pub struct Args<'arg> {
    pub driver: bald_args_pe_gnu::ParserDriver,
    /// Parser-only token roles consumed when the runtime hashes argv.
    pub relink_ignored_args: bald_args_common::IgnoredArgs<'arg>,
    pub common: CommonArgs<'arg>,
    pub elf: ElfArgs,
    pub macho: MachoArgs,
    pub pe: PeArgs,
}

impl Args<'_> {
    /// The name of a PE image the automatic driver found from its inputs:
    /// lld's default, `a.exe` or `a.dll`, not `a.out`. lld-link command lines
    /// already name theirs after the first input.
    pub fn detected_image(&self, coff: bool) -> Option<&'static str> {
        let dll = self.elf.output_kind.is_shared() || self.pe.gnu_dll;
        (coff && !self.common.output_explicit && !self.pe.lld_link).then_some(if dll { "a.dll" } else { "a.exe" })
    }
}

/// The command inputs stay shared through native dispatch. ELF script
/// processing can still update its own options while startup prices are live.
///
/// ```compile_fail,E0596
/// fn reorder(args: bald_args_types::BackendArgs<'_, '_>) {
///     args.common.inputs.reverse();
/// }
/// ```
pub struct BackendArgs<'call, 'arg> {
    pub common: &'call CommonArgs<'arg>,
    pub elf: &'call mut ElfArgs,
    pub macho: &'call MachoArgs,
    pub pe: &'call PeArgs,
}
