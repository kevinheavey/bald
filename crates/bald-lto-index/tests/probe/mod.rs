//! Exercise the socket protocol even on a host with no LLVMgold. The C
//! plugin uses GNU ABI numbers independently of the Rust declarations.
use anyhow::{Result, ensure};
use bald_lto::{InputFdPolicy, LtoPlugin};
use bald_lto_abi::{LDPR_PREVAILING_DEF, LocalHandle, OnloadFailed, OutputKind};
use bald_lto_index::host::Host;
use std::{fs, path::PathBuf, process::Command, rc::Rc};

const DATA: &[u8] = b"mapped member contents";
const MEMBER: &str = "an archive.a(member.o)";
const OUTPUT: &str = "generated object.o";

fn load<'a>(path: &str, mode: u8, isolated: bool) -> Result<Host<'a>> {
    let opts = [format!("mode={mode}"), format!("until={}", std::process::id()), OUTPUT.into()];
    if isolated {
        static SESSION: bald_par::Turnstile = bald_par::Turnstile::new();
        Host::isolated(path, &opts, "out", OutputKind::Executable, &[], Rc::new(SESSION.enter()), None)
    } else {
        let plugin =
            LtoPlugin::load(path, &opts, "out", OutputKind::Executable, InputFdPolicy::RetainThroughFinish, &[], None)?;
        Ok(Host::local(path, plugin, None))
    }
}

fn check(path: &str, isolated: bool) -> Result<()> {
    {
        let mut host = load(path, 8, isolated)?;
        assert_eq!(
            host.claim_module(MEMBER, bald_lto_input_fd::module::Module::memory(DATA), false)?,
            Some(LocalHandle(0))
        );
        assert!(
            host.take_symbols(LocalHandle(0)).is_empty(),
            "probe-only member exported symbols, isolated={isolated}"
        );
        assert!(host.finish(vec![])?.objects.is_empty());
        host.cleanup()?;
    }
    {
        let mut host = load(path, 7, isolated)?;
        let members = [(MEMBER, DATA, false), ("active.o", DATA, true), ("unused.o", DATA, false)];
        assert_eq!(
            host.claim_many_with_used(&members)?,
            [Some(LocalHandle(0)), Some(LocalHandle(1)), Some(LocalHandle(2))]
        );
        assert_eq!(host.claim("last.o", DATA)?, Some(LocalHandle(3)));
        for i in [2, 0] {
            assert!(host.take_symbols(LocalHandle(i)).is_empty());
            assert!(host.comdat_keys(LocalHandle(i)).is_empty());
        }
        for i in [3, 1] {
            let symbols = host.take_symbols(LocalHandle(i));
            assert_eq!(symbols.len(), 1);
            let s = &symbols[0];
            assert_eq!(s.name, b"probe");
            assert_eq!((s.kind, s.visibility, s.size, s.has_comdat), (1, 2, 0x1_0000_0003, true));
            assert_eq!(host.comdat_keys(LocalHandle(i)), [(0, b"archive group".to_vec())]);
            assert!(host.take_symbols(LocalHandle(i)).is_empty());
        }
        let generated = host.finish(vec![(3, vec![LDPR_PREVAILING_DEF]), (1, vec![LDPR_PREVAILING_DEF])])?;
        assert_eq!(generated.objects, [PathBuf::from(OUTPUT)]);
        host.cleanup()?;
    }
    {
        let mut host = load(path, 4, isolated)?;
        assert!(host.claim_many(&[])?.is_empty());
        assert_eq!(host.claim_many(&[(MEMBER, DATA), ("b.o", DATA)])?, [Some(LocalHandle(0)), Some(LocalHandle(1))]);
        assert_eq!(host.claim("c.o", DATA)?, Some(LocalHandle(2)));
        let generated = host.finish((0..3).rev().map(|i| (i, vec![LDPR_PREVAILING_DEF])).collect())?;
        assert_eq!(generated.objects, [PathBuf::from(OUTPUT)]);
        assert_eq!(generated.libraries, ["first", "second", "first"]);
        assert_eq!(generated.library_paths, [PathBuf::from("/probe/lib")]);
        host.cleanup()?;
    }
    {
        let Err(error) = load(path, 5, isolated) else { anyhow::bail!("onload failure ignored") };
        let failure = error.downcast_ref::<OnloadFailed>().unwrap();
        assert_eq!(failure.path, path);
        assert_eq!(failure.status, 3);
    }
    let tail = vec![0u8; 2 << 20];
    // The process mode 13 leaves behind lives as long as this test. The link
    // must not wait for it to learn that its host ended.
    let modes: &[u8] = if isolated { &[2, 3, 9, 10, 13] } else { &[2, 3, 9, 10] };
    for &mode in modes {
        let mut host = load(path, mode, isolated)?;
        let error = match mode {
            2 => host.claim_many(&[(MEMBER, DATA), ("tail.o", &tail)]).unwrap_err(),
            10 => host.claim(MEMBER, DATA).unwrap_err(),
            _ => {
                assert_eq!(host.claim(MEMBER, DATA)?, Some(LocalHandle(0)));
                host.finish(vec![(0, vec![LDPR_PREVAILING_DEF])]).err().expect("finish failure ignored")
            }
        };
        let expected = match mode {
            2 => "LTO plugin claim_file failed (3)",
            3 | 13 => "LTO plugin compilation failed (3)",
            9 => "produced no object files",
            _ => "failed during claim",
        };
        ensure!(error.to_string().contains(expected), "mode {mode}, isolated={isolated}: {error:#}");
    }
    Ok(())
}

pub fn run() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let source = dir.path().join("probe.c");
    fs::write(&source, include_str!("../../../bald-lto/tests/probe.c"))?;
    let library = dir.path().join("probe.so");
    let status = Command::new("cc")
        .args(["-shared", "-fPIC", "-Wall", "-Werror"])
        .arg(source)
        .arg("-o")
        .arg(&library)
        .status()?;
    ensure!(status.success(), "compiling GNU ABI probe failed");
    let path = library.to_str().unwrap();
    let count = || fs::read_dir("/proc/self/fd").map(Iterator::count);
    let before = count()?;
    for isolated in [false, true] {
        check(path, isolated)?;
        assert_eq!(count()?, before, "descriptor leak, isolated={isolated}");
    }
    eprintln!("GNU ABI probe passed for local and isolated hosts");
    Ok(())
}
