use anyhow::Result;
use bald_args_elf::OptimizationArgs;
use bald_args_state::{CoffLimit, ParseState, PrintRequest};
use bald_driver_options::{Driver, scan::controls};
use bald_input_format::{Detection, InputFormat};
use std::ffi::OsStr;

/// The native CLI follows its inputs. Compatible driver names retain their
/// configured-target report, including information requests without inputs.
#[cold]
pub fn infer_output_format(
    par: &bald_par::Par,
    state: &mut ParseState<'_>,
    frontend: Option<InputFormat>,
) -> Result<String> {
    let remap = OptimizationArgs::remap_rules(&state.optimization.args.remap_inputs);
    let target = frontend.or(if state.macho.ld64_syntax || state.macho.arch.is_some() {
        Some(InputFormat::Macho)
    } else if state.pe.lld_link || state.pe.machine.is_some() {
        Some(InputFormat::Coff)
    } else {
        None
    });
    let (detection, elf_arch, coff_machine) = bald_input_format::probe_output_target(
        par,
        state.common.args.chroot.as_deref(),
        &state.input.inputs,
        &state.pe.definitions,
        remap.as_deref(),
        bald_input_format::DetectFlags { lld: state.common.mode.lld(), open_target: target.is_none() },
    );
    let format = match detection {
        Detection::Recognized(format) => {
            if let Some(target) = target {
                anyhow::ensure!(target == format, "this link targets {target:?} but its input is {format:?}");
            }
            format
        }
        Detection::Unreadable(error) => {
            let (path, error) = error.into_parts();
            return Err(anyhow::Error::new(error).context(format!("cannot read input {}", path.display())));
        }
        Detection::Unknown { .. } | Detection::AmbiguousBitcode { .. } => target.unwrap_or(InputFormat::Elf),
    };
    let name = match format {
        InputFormat::Elf => {
            state.finish_output_format()?;
            if let Some(raw) = state.optimization.args.oformat {
                return Ok(format!("{}\n", raw.name()));
            }
            let script = state.script.script_targets.iter().find_map(|name| bald_script_targets::format_arch(name));
            let arch = state.optimization.args.emulation.or(script).or(elf_arch).ok_or_else(|| {
                anyhow::anyhow!("--print-output-format cannot determine the ELF architecture; pass -m EMULATION")
            })?;
            bald_script_targets::canonical_format(arch)
        }
        InputFormat::Coff => {
            anyhow::ensure!(state.optimization.args.emulation.is_none(), "an ELF -m emulation requires ELF inputs");
            anyhow::ensure!(!state.optimization.args.oformat_explicit, "--oformat requires ELF inputs");
            let machine = state.pe.machine.or(coff_machine).ok_or_else(|| {
                anyhow::anyhow!("--print-output-format cannot determine the PE/COFF machine; pass /machine:NAME")
            })?;
            bald_args_pe_gnu::pe_output_format(machine, state.common.mode.relocatable())
        }
        InputFormat::Macho | InputFormat::Wasm => {
            anyhow::bail!("--print-output-format is only available for ELF and PE/COFF targets");
        }
    };
    Ok(format!("{name}\n"))
}

#[cold]
pub fn finish(state: &mut ParseState<'_>, pe_gnu: bool, program: Option<&OsStr>) -> Result<Option<String>> {
    if !state.common.information.print_output_format && !state.elf_link.args.verbose {
        return Ok(None);
    }
    let arch = state.optimization.args.emulation.unwrap_or_else(bald_args_gnu_defaults::host);
    let explicit = state.common.information.output_format.as_deref();
    let format = explicit.unwrap_or_else(|| bald_script_targets::canonical_format(arch));
    let mut text = String::new();
    if state.elf_link.args.verbose
        && !state.common.mode.lld()
        && !pe_gnu
        && !state.pe.lld_link
        && !state.macho.ld64_syntax
        && !matches!(bald_args_spelling::program::name(program), Some("bald-macho" | "bald-pe"))
    {
        let dirs = if state.common.information.no_standard_libraries {
            Vec::new()
        } else {
            bald_args_gnu_defaults::search_dirs(arch)
        };
        text = bald_args_gnu_defaults::verbose_with_bind_now(
            format,
            arch,
            state.common.args.image_base.unwrap_or_else(|| {
                if state.common.mode.shared() || state.common.mode.pie() { 0 } else { arch.default_image_base() }
            }),
            &dirs,
            state.elf_link.z.now,
        );
    }
    // GNU ld prints the format after the verbose script, then links any inputs.
    if state.common.information.print_output_format {
        let selected = bald_args_pe_gnu::output_format(
            program,
            pe_gnu || state.pe.lld_link,
            state.macho.ld64_syntax,
            state.pe.machine,
            state.common.mode.relocatable(),
            explicit,
        )
        .map_err(anyhow::Error::msg)?;
        text.push_str(selected.or(explicit).unwrap_or(format));
        text.push('\n');
    }
    if text.is_empty() {
        return Ok(None);
    }
    if state.input.inputs.is_empty() {
        return Ok(Some(text));
    }
    anyhow::ensure!(
        !bald_special_output::names_stdout(&state.common.args.output),
        "cannot write both the linked image and text reports to standard output"
    );
    use std::io::Write as _;
    let _ = std::io::stdout().write_all(text.as_bytes());
    Ok(None)
}

pub enum Reply {
    Driver(PrintRequest),
    Coff(PrintRequest),
}

#[cold]
pub fn coff_version_requested(words: &[&str], driver: Driver) -> bool {
    driver == Driver::Coff && controls(words, || driver, |arg| arg.eq_ignore_ascii_case("--version")).next().is_some()
}

fn plan<'a>(words: &[&'a str], driver: Driver, reply: Reply) -> (PrintRequest, Driver, Option<CoffLimit<&'a str>>) {
    let request = match reply {
        Reply::Driver(request) => return (request, driver, None),
        Reply::Coff(r @ (PrintRequest::Help | PrintRequest::DetailedHelp | PrintRequest::Version)) => r,
        Reply::Coff(request) => return (request, Driver::Coff, None),
    };
    let last = controls(words, || driver, |arg| CoffLimit::parse(arg).is_some()).last();
    let help = matches!(request, PrintRequest::Version)
        && controls(words, || driver, bald_args_pe_options::slash::is_help).next().is_some();
    let pending = bald_args_coff_error_limit::pending_for_reply(last);
    (if help { PrintRequest::Help } else { request }, Driver::Coff, pending)
}

/// COFF validates the winning error limit even when it only prints information.
#[cold]
pub fn render_request(
    words: &[&str],
    driver: Driver,
    reply: Reply,
    linking: bool,
    mut render: impl FnMut(PrintRequest, Driver) -> String,
) -> Result<String> {
    let (request, driver, pending) = plan(words, driver, reply);
    let text = render(request, driver);
    if let Some(operand) = pending {
        if linking {
            use std::io::Write as _;
            std::io::stdout().lock().write_all(text.as_bytes())?;
        }
        return Err(bald_args_coff_error_limit::invalid(&operand, Ok(())));
    }
    Ok(text)
}
