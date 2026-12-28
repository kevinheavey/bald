#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod probe;

// The isolated host execs the calling binary. Dispatch that invocation
// through the real protocol instead of the Rust test argument parser.
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn main() {}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn main() -> anyhow::Result<()> {
    use bald_lto::{InputFdPolicy, LtoPlugin};
    use bald_lto_abi::{LDPK_DEF, LDPK_WEAKDEF, LDPR_PREVAILING_DEF, LocalHandle, OutputKind};
    use bald_lto_index::host::Host;
    use std::{fs, path::PathBuf, process::Command, rc::Rc};

    let args: Vec<_> = std::env::args().skip(1).collect();
    if let Some(result) = bald_lto_index::maybe_run_worker(&args.iter().map(String::as_str).collect::<Vec<_>>()) {
        return result;
    }
    probe::run()?;
    let config = match Command::new("llvm-config").args(["--libdir", "--bindir"]).output() {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("skipping: plugin comparison, llvm-config missing");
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
        eprintln!("skipping: plugin comparison, LLVMgold.so or llvm-as missing");
        return Ok(());
    }
    let plugin = plugin.to_str().unwrap();
    let dir = tempfile::tempdir()?;
    let output = dir.path().join("out");
    let output = output.to_str().unwrap();
    let assemble = |name: &str, ir: &str| -> anyhow::Result<Vec<u8>> {
        let path = dir.path().join(format!("{name}.ll"));
        fs::write(
            &path,
            format!(
                "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"\ntarget triple = \"x86_64-unknown-linux-gnu\"\n{ir}\n"
            ),
        )?;
        let result = Command::new(&assembler).arg(path).args(["-o", "-"]).output()?;
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        Ok(result.stdout)
    };
    let a = assemble("alpha", "define i32 @alpha() { ret i32 17 }")?;
    let b = assemble("beta", "$group = comdat any\ndefine weak_odr hidden i32 @beta() comdat($group) { ret i32 29 }")?;
    let private = assemble("private", "define internal i32 @internal_only() { ret i32 11 }")?;
    let inputs =
        [("alpha.bc", a.as_slice()), ("other", b"other data" as &[u8]), ("beta.bc", &b), ("no exports.bc", &private)];
    fn claim<'a>(host: &mut Host<'a>, inputs: &[(&str, &'a [u8])]) -> anyhow::Result<Vec<(usize, Vec<i32>)>> {
        assert_eq!(host.claim_many(&inputs[..3])?, [Some(LocalHandle(0)), None, Some(LocalHandle(2))]);
        assert_eq!(host.claim(inputs[3].0, inputs[3].1)?, Some(LocalHandle(3)));
        assert!(host.take_symbols(LocalHandle(3)).is_empty());
        let mut resolutions = vec![(3, vec![])];
        for (idx, name, kind, visibility) in [(2, b"beta".as_slice(), LDPK_WEAKDEF, 2), (0, b"alpha", LDPK_DEF, 0)] {
            let symbols = host.take_symbols(LocalHandle(idx));
            assert_eq!(symbols.len(), 1);
            let s = &symbols[0];
            assert_eq!(s.name, name);
            assert_eq!((s.kind, s.visibility, s.has_comdat), (kind, visibility, idx == 2));
            if idx == 2 {
                assert_eq!(host.comdat_keys(LocalHandle(idx)), [(0, b"group".to_vec())]);
            }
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
        for object in generated.objects {
            assert!(!object.try_exists()?, "cleanup left {object:?}");
        }
        Ok(bytes)
    }
    // There is one session at a time in this single-threaded driver.
    static SESSION: bald_par::Turnstile = bald_par::Turnstile::new();
    let isolated = |opts: &[String]| {
        Host::isolated(plugin, opts, output, OutputKind::Executable, &[], Rc::new(SESSION.enter()), None)
    };
    let remote = compile(isolated(&[])?, &inputs)?;
    let local =
        LtoPlugin::load(plugin, &[], output, OutputKind::Executable, InputFdPolicy::RetainThroughFinish, &[], None)?;
    assert!(compile(Host::local(plugin, local, None), &inputs)? == remote, "host code generation differs");
    // Equality alone would miss the same wrong code from both hosts.
    let caller = dir.path().join("caller.c");
    fs::write(&caller, "int alpha(void), beta(void); int main(void) { return alpha() != 17 || beta() != 29; }")?;
    let mut link = Command::new("cc");
    link.arg(caller);
    for (i, bytes) in remote.iter().enumerate() {
        let file = dir.path().join(format!("generated-{i}.o"));
        fs::write(&file, bytes)?;
        link.arg(file);
    }
    assert!(link.arg("-o").arg(output).status()?.success());
    assert!(Command::new(output).status()?.success());
    // LLVMgold exits during all_symbols_read in this mode. Even a
    // successful process exit cannot substitute for a completed reply.
    let mut host = isolated(&["disable-output".into()])?;
    let resolutions = claim(&mut host, &inputs)?;
    let Err(error) = host.finish(resolutions) else { anyhow::bail!("missing reply accepted") };
    assert!(error.to_string().contains("LTO plugin host exited"), "{error:#}");
    assert!(host.claim("later.bc", &a).unwrap_err().to_string().contains("session is closed"));
    host.cleanup()?;
    eprintln!("LLVMgold host comparison, generated code and worker exit passed");
    Ok(())
}
