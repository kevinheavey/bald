// Use the same allocator as the universal linker.
#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

pub fn run<const REPLAY: bool>() {
    let replay = REPLAY;
    bald_args_spelling::program::set_cli_version(env!("CARGO_PKG_VERSION"));
    bald_bumpalloc::configure_one_shot_process();
    bald_bumpalloc::prefer_huge_pages();
    let outcome = bald_env::isolated::outcome();
    let mut color = bald_args_diagnostics::ColorMode::Auto;
    let result = (|| -> anyhow::Result<()> {
        let args = bald_response::Arguments::load()?;
        if let Some(request) = args.isolated() {
            anyhow::ensure!(
                request.target == bald_env::isolated::Target::Wasm,
                "isolated linker does not support the requested output format"
            );
            if let Some(maximum) = request.maximum {
                bald_execution::set_process_maximum(maximum);
            }
        }
        #[cfg(target_os = "linux")]
        let arguments = bald_loader_host::retain(if replay {
            // SAFETY: the companion entry point owns the inherited private
            // descriptor; no Rust File has taken ownership before replay.
            let args = unsafe { bald_loader_host::replay(args)? };
            if bald_loader_host::replayed() {
                bald_subprocess::prefer_early_exit();
            }
            args
        } else {
            args
        });
        #[cfg(target_os = "linux")]
        let args = arguments.as_ref();
        #[cfg(not(target_os = "linux"))]
        let _ = replay;
        let argv: Vec<_> = args.iter().collect();
        #[expect(clippy::disallowed_methods, reason = "a root: a bald-wasm command-line link starts here")]
        let linked = bald_par::Par::enter(|par| bald_wasm_frontend::run_one_shot(par, &argv, outcome.is_some()));
        linked.inspect_err(|_| {
            color = bald_args_diagnostics::color_mode_with_operands(&argv, bald_args_spelling::wasm::separate_value);
        })?;
        Ok(bald_env::isolated::complete(outcome.as_deref())?)
    })();
    if let Err(error) = result {
        let error = bald_error::categorize(bald_error_core::ErrorKind::InvalidInvocation, error);
        bald_error::report_as("bald-wasm", color.enabled(), &error, outcome.as_deref());
        std::process::exit(1);
    }
}
