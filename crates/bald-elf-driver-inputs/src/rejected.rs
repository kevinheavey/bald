//! Run LLD's input-reading phase for a command that cannot reach the writer.
use bald_args_diagnostics::{
    Diagnostics,
    input_errors::{self, OptionError, Terminal},
};
use bald_args_native::rejected::RejectedElfInputs;
use bald_error_core::{Error, ErrorKind};
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;

#[cold]
pub fn diagnose(
    par: &bald_par::Par,
    rejected: RejectedElfInputs<'_>,
    diagnostics: &Diagnostics,
    error: Error,
) -> Error {
    let (state, option) = match rejected {
        RejectedElfInputs::AfterFormatError(state) => (state, OptionError::BeforeInputs(error)),
        RejectedElfInputs::BeforeModeError(state) => (state, OptionError::AfterInputs(error)),
    };
    let storage = LinkStorage::new();
    let remap = bald_args_elf::OptimizationArgs::remap_rules(&state.optimization.args.remap_inputs);
    let context = InputContext::new(&storage, Default::default(), false, false, remap)
        .with_lld(true)
        .with_diagnostics(diagnostics)
        .with_chroot(state.common.args.chroot.as_deref())
        .with_sysroot(state.elf_link.args.sysroot.as_deref())
        .with_default_library_dirs(false, state.optimization.args.emulation)
        .without_script_search_dirs(state.common.information.no_standard_libraries)
        .with_literal_input_mode(state.script.literal_input_mode)
        .with_script_pages((state.elf_link.z.max_page_size, state.elf_link.z.flags.common_page_size))
        .with_script_memory(
            state
                .elf_dynamic
                .cli_script_order
                .as_ref()
                .map(|order| bald_script_types::memory::Order { initial: None, events: order.memory.clone() }),
        );
    context.script_format.configure_modes(&state.script.input_format_events);
    context.script_format.configure(
        state
            .script
            .script_targets
            .first()
            .map(String::as_str)
            .or_else(|| state.optimization.args.emulation.map(bald_script_targets::canonical_format)),
        state.optimization.args.big_endian,
    );
    let groups = bald_input::rejected_elf_inputs(par, &context, &state.input.inputs, &state.input.lib_dirs);
    let inputs = groups
        .unwrap_or_else(|error| vec![Err(error)])
        .into_iter()
        .map(|input| input.map_err(|error| bald_error::categorize(ErrorKind::InvalidInput, error)));
    let donors =
        state.elf_link.args.just_symbol_positions.iter().zip(&state.elf_link.args.just_symbols).map(|(&at, path)| {
            let donor = super::donors::object(par, &context, path, true, None)
                .map(drop)
                .map_err(|error| bald_error::categorize(ErrorKind::InvalidInput, error));
            (at, donor)
        });
    match input_errors::finish_rejected(option, inputs, donors, diagnostics.error_limit(), |error| {
        diagnostics.input_error(format_args!("{error:#}"));
    }) {
        Terminal::Error(error) => error,
        Terminal::LimitAfter(last) => bald_error::message(last.kind(), input_errors::LIMIT_REACHED),
    }
}
