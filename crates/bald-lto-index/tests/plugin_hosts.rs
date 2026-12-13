// The isolated host execs the calling binary. Dispatch that invocation
// through the real protocol instead of the Rust test argument parser.
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn main() {}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn main() -> anyhow::Result<()> {
    use bald_lto::{InputFdPolicy, LtoPlugin};
    use bald_lto_abi::{LDPO_EXEC, LDPR_PREVAILING_DEF};
    use bald_lto_index::host::Host;
    use std::{fs, path::PathBuf, process::Command, rc::Rc};

    let args: Vec<_> = std::env::args().skip(1).collect();
    if let Some(result) = bald_lto_index::maybe_run_worker(&args.iter().map(String::as_str).collect::<Vec<_>>()) {
        return result;
    }
    let config = match Command::new("llvm-config").args(["--libdir", "--bindir"]).output() {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("skipping plugin comparison, llvm-config missing");
            return Ok(());
        }
        result => result?,
    };
    anyhow::ensure!(config.status.success(), "llvm-config failed: {}", config.status);
    let paths = String::from_utf8(config.stdout)?;
    let mut paths = paths.lines();
    let plugin = PathBuf::from(paths.next().unwrap()).join("LLVMgold.so");
    let assembler = PathBuf::from(paths.next().unwrap()).join("llvm-as");
    if !plugin.try_exists()? || !assembler.try_exists()? {
        eprintln!("skipping plugin comparison, LLVMgold.so or llvm-as missing");
        return Ok(());
    }
    let plugin = plugin.to_str().unwrap();
    let dir = tempfile::tempdir()?;
    let output = dir.path().join("out");
    let output = output.to_str().unwrap();
    let assemble = |name: &str, value: u32| -> anyhow::Result<Vec<u8>> {
        let path = dir.path().join(format!("{name}.ll"));
        fs::write(
            &path,
            format!(
                "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"\ntarget triple = \"x86_64-unknown-linux-gnu\"\ndefine i32 @{name}() {{ ret i32 {value} }}\n"
            ),
        )?;
        let result = Command::new(&assembler).arg(path).args(["-o", "-"]).output()?;
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        Ok(result.stdout)
    };
    let a = assemble("alpha", 17)?;
    let b = assemble("beta", 29)?;
    let inputs = [("alpha.bc", a.as_slice()), ("other", b"other data" as &[u8]), ("beta.bc", &b)];
    fn claim<'a>(host: &mut Host<'a>, inputs: &[(&str, &'a [u8])]) -> anyhow::Result<Vec<(usize, Vec<i32>)>> {
        let handles = host.claim_many(inputs)?;
        assert_eq!(handles, [Some(0), None, Some(2)]);
        let mut resolutions = Vec::new();
        for (idx, name) in handles.into_iter().flatten().zip([b"alpha".as_slice(), b"beta"]) {
            let symbols = host.take_symbols(idx);
            assert_eq!(symbols.len(), 1);
            assert_eq!(symbols[0].name, name);
            resolutions.push((idx, vec![LDPR_PREVAILING_DEF]));
        }
        Ok(resolutions)
    }
    fn compile<'a>(mut host: Host<'a>, inputs: &[(&str, &'a [u8])]) -> anyhow::Result<Vec<Vec<u8>>> {
        let resolutions = claim(&mut host, inputs)?;
        let generated = host.finish(resolutions)?;
        assert!(generated.libraries.is_empty() && generated.library_paths.is_empty());
        let bytes = generated.objects.iter().map(fs::read).collect::<std::io::Result<Vec<_>>>()?;
        assert!(!bytes.is_empty() && bytes.iter().all(|file| file.starts_with(b"\x7fELF")));
        host.cleanup()?;
        Ok(bytes)
    }
    // There is one session at a time in this single-threaded driver.
    static SESSION: bald_par::Turnstile = bald_par::Turnstile::new();
    let isolated = |opts: &[String]| Host::isolated(plugin, opts, output, LDPO_EXEC, &[], Rc::new(SESSION.enter()));
    let remote = compile(isolated(&[])?, &inputs)?;
    let local = LtoPlugin::load(plugin, &[], output, LDPO_EXEC, InputFdPolicy::RetainThroughFinish, &[], None)?;
    assert!(compile(Host::local(plugin, local, false), &inputs)? == remote, "host code generation differs");
    // LLVMgold exits during all_symbols_read in this mode. Even a
    // successful process exit cannot substitute for a completed reply.
    let mut host = isolated(&["disable-output".into()])?;
    let resolutions = claim(&mut host, &inputs)?;
    let Err(error) = host.finish(resolutions) else { anyhow::bail!("missing reply accepted") };
    assert!(error.to_string().contains("LTO plugin host exited"), "{error:#}");
    Ok(())
}
