use bald_error_core::ErrorKind;
use bald_input_format::InputFormat;
use bald_native_types::{CliFailure, Completion, Invocation, LinkRequest, NativeBackend};

/// Link ELF inputs through the shared invocation runtime.
pub fn link(argv: &[&str], invocation: Invocation) -> Result<Completion, CliFailure> {
    bald_native_runtime::link(argv, invocation, Some(InputFormat::Elf), &Backend)
}

pub struct Backend;

impl NativeBackend for Backend {
    fn rejected_elf_inputs(
        &self,
        par: &bald_par::Par,
        inputs: bald_args_native::rejected::RejectedElfInputs<'_>,
        diagnostics: &bald_args_diagnostics::Diagnostics,
        error: bald_error_core::Error,
    ) -> bald_error_core::Error {
        bald_elf_driver_inputs::rejected::diagnose(par, inputs, diagnostics, error)
    }

    fn link<'arg: 'link, 'link>(
        &self,
        par: &bald_par::Par,
        request: LinkRequest<'arg, 'link, '_>,
    ) -> bald_error_core::Result<()> {
        let LinkRequest {
            input_context, diagnostics, output_transaction, args, timer, execution, cache_commit, ..
        } = request;
        if args.macho.lto_adapter.is_some() || args.macho.lto_library.is_some() {
            let flag = if args.macho.lto_adapter.is_some() { "--lto-adapter" } else { "--lto-library" };
            return Err(bald_error::message(
                ErrorKind::UnsupportedFeature,
                format!("{flag} is not supported for ELF; use --plugin to select the LTO plugin"),
            ));
        }
        if bald_driver_reports::uses_pe_only_options(args) {
            return Err(bald_driver_reports::pe_only_options_error(args));
        }
        let script = args.elf.script.script_sections.as_deref();
        let late = script.and_then(|s| bald_script_decls::late_header_load(s.phdrs()));
        if let Some(decl) = late.filter(|_| !args.elf.linking.ld_lld) {
            return Err(bald_error::message(
                ErrorKind::InvalidInvocation,
                format!(
                    "PHDRS: `{}`: {}",
                    decl.name, "PHDRS and FILEHDR are not supported when prior PT_LOAD headers lack them"
                ),
            ));
        }
        let mut elf_args = bald_args_script::LinkConfiguration { common: &args.common, elf: &mut args.elf };
        bald_elf_driver::link(
            par,
            input_context,
            diagnostics,
            output_transaction,
            &mut elf_args,
            timer,
            execution,
            cache_commit,
        )
    }
}
