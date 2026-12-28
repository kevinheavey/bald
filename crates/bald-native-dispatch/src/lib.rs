use bald_input_format::InputFormat;
use bald_native_types::{CliFailure, Completion, Invocation, LinkRequest, NativeBackend, NativeFormat};

/// Run one link, detecting its format when the invocation leaves it unspecified.
pub fn link(argv: &[&str], invocation: Invocation) -> Result<Completion, CliFailure> {
    bald_dso_gnu_hash::retrying_without_tables(|| bald_native_runtime::link(argv, invocation, None, &Universal))
}

struct Universal;

impl NativeBackend for Universal {
    fn rejected_elf_inputs(
        &self,
        par: &bald_par::Par,
        inputs: bald_args_native::rejected::RejectedElfInputs<'_>,
        diagnostics: &bald_args_diagnostics::Diagnostics,
        error: bald_error_core::Error,
    ) -> bald_error_core::Error {
        bald_elf_frontend::Backend.rejected_elf_inputs(par, inputs, diagnostics, error)
    }

    fn link<'arg: 'link, 'link>(
        &self,
        par: &bald_par::Par,
        request: LinkRequest<'arg, 'link, '_>,
    ) -> bald_error_core::Result<()> {
        match request.input_format {
            NativeFormat::Elf => bald_elf_frontend::Backend.link(par, request),
            NativeFormat::Macho => bald_macho_frontend::Backend.link(par, request),
            NativeFormat::Coff => bald_pe_frontend::Backend.link(par, request),
        }
    }

    fn wasm(
        &self,
        par: &bald_par::Par,
        argv: &[&str],
        invocation: Invocation,
        probe: bool,
    ) -> Option<Result<Completion, CliFailure>> {
        if bald_args_spelling::program::flavor(invocation.program()).is_some()
            || invocation.program().is_some_and(bald_args_spelling::names_ld_bfd)
        {
            return None;
        }
        let process = invocation.is_one_shot();
        let parsed = if probe {
            bald_wasm_args::parse_detected(par, argv, process, |par, paths| {
                bald_input_format::detect_paths(par, paths) == Some(InputFormat::Wasm)
            })?
        } else {
            bald_wasm_args::parse_link(argv, process)
        };
        if process {
            bald_memory_advice::allow_thp_for_link();
            bald_memory_advice::process_heap::advise();
            bald_bumpalloc::prefer_huge_pages();
        }
        Some(
            parsed
                .and_then(|parsed| match parsed {
                    Some(parsed) => {
                        bald_wasm_frontend::run_impl(par, argv, process, invocation.outcome().is_some(), Some(parsed))
                    }
                    None => Ok(()),
                })
                .map(|()| Completion::default())
                .map_err(|error| {
                    CliFailure::categorized(bald_error_core::ErrorKind::InvalidInvocation, error).with_color(
                        bald_args_diagnostics::color_mode_with_operands(argv, bald_args_spelling::wasm::separate_value)
                            .enabled(),
                    )
                }),
        )
    }

    fn wasm_help(&self, invocation: Invocation) -> Option<&'static str> {
        bald_args_spelling::program::flavor(invocation.program()).is_none().then_some(bald_wasm_args::HELP)
    }
}
