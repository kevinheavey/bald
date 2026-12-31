use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const SOURCE: &str = include_str!("../../fixtures/reach/union_moves.rs");
const OWNERS: &str = r#"
#[test]
fn release_exactly_once(){
    use std::sync::atomic::{AtomicUsize, Ordering};
    static DROPS: AtomicUsize=AtomicUsize::new(0);
    struct Tracked(u64);
    impl Drop for Tracked {
        fn drop(&mut self){ DROPS.fetch_add(1,Ordering::SeqCst); }
    }
    let moved: Tracked = unsafe { transfer(Wrapped(Tracked(17))) };
    assert_eq!(DROPS.load(Ordering::SeqCst),0);
    assert_eq!(moved.0,17);
    drop(moved);
    assert_eq!(DROPS.load(Ordering::SeqCst),1);
    let oversized=std::panic::catch_unwind(|| unsafe { transfer::<Tracked,[u8;64]>(Tracked(33)) });
    assert!(oversized.is_err());
    assert_eq!(DROPS.load(Ordering::SeqCst),2);
}

#[test]
fn preserves_unaligned_and_zero_sized_inputs() {
    let source = [13u8,2,9,11,47,88,56,0,100];
    let word: u64 = unsafe { transfer(source) };
    assert_eq!(word,u64::from_ne_bytes(source[..8].try_into().unwrap()));
    let _:() = unsafe { transfer(()) };
    let _:() = unsafe { transfer(3u64) };
}
"#;

fn package(dir: &Path, source: &str) -> Result<Package> {
    let src = dir.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package { src, edition: "2024".into(), test: true, ..Default::default() })
}

fn native(dir: &Path, p: &Package) -> Result<String> {
    let rustc = || {
        let mut cmd = Command::new("rustc");
        cmd.args(["--edition=2024", "--crate-name", "transfer_probe", "-O", "-Cpanic=unwind"])
            .arg(p.src.join("lib.rs"));
        cmd
    };
    let bin = dir.join("run");
    ensure!(rustc().args(["--test", "-o"]).arg(&bin).status()?.success(), "native compilation");
    ensure!(Command::new(&bin).status()?.success(), "native transfer test");
    let object = dir.join("native.o");
    ensure!(
        rustc().args(["--crate-type=lib", "--emit=obj", "-o"]).arg(&object).status()?.success(),
        "object compilation"
    );
    let out = Command::new("objdump").args(["-dr", "-C", "--no-show-raw-insn", "-M", "intel"]).arg(object).output()?;
    let text = String::from_utf8(out.stdout)?;
    ensure!(
        out.status.success() && text.contains("<transfer_probe::narrow>") && text.contains("<transfer_probe::unpack>"),
        "missing by-value transfer code"
    );
    Ok(text)
}

#[test]
fn alias_order_drops_and_machine_code() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let root = tempfile::tempdir()?;
    let dir = root.path();
    let source = format!("{SOURCE}\n{OWNERS}");
    let p = package(dir, &source)?;
    let reference = native(dir, &p)?;
    let edit = apply(&p.src, "transfer_probe", &p, &resolver)?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 1);
    let result = fs::read_to_string(p.src.join("lib.rs"))?;
    assert!(result.contains("::core::mem::transmute_copy(&Held::new(item))"));
    assert!(!result.contains("union Window"));
    assert_eq!(native(dir, &p)?, reference);
    Ok(())
}

#[test]
fn reject_similar_looking_moves() -> Result<()> {
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let root = tempfile::tempdir()?;
    let core = SOURCE.split_once("#[repr(transparent)]").unwrap().0;
    let guard = "assert!(bytes::<In>() >= bytes::<Out>());";
    let guardless = core.replace(guard, "");
    let local = core.replace(", size_of as bytes", "").replace("{ManuallyDrop as Held}", "ManuallyDrop as Held");
    for (n, bad) in [
        guardless,
        core.replace(guard, "assert!(bytes::<Out>() >= bytes::<In>());"),
        core.replace(guard, "assert!(bytes::<In>() >= bytes::<Out>()); let _=bytes::<Out>();"),
        core.replace("#[repr(C)]", ""),
        core.replace("#[repr(C)]", "#[repr(C,packed)]"),
        core.replace("    target:", "    #[cfg(all())] target:"),
        core.replace("    target:", "    unused: u32, target:"),
        core.replace("pub const unsafe", "#[cfg(test)] pub const unsafe"),
        core.replace("#[inline(always)]", "macro_rules! assert { ($e:expr) => { if !$e {} } }"),
        format!("{local}\nconst fn bytes<T>()->usize{{0}}"),
        core.replace("initial: Held::new(item)", "initial: { let x=item; Held::new(x) }"),
    ]
    .into_iter()
    .enumerate()
    {
        let p = package(root.path(), &bad)?;
        for test in [false, true] {
            resolver.mir_mode("transfer_probe", &p, &p.src, test)?;
        }
        let error = apply(&p.src, "transfer_probe", &p, &resolver).unwrap_err();
        let message = format!("{error:#}");
        ensure!(
            message.contains("no checked local")
                || message.contains("differ in test mode")
                || message.contains("two plain fields"),
            "case {n} rejected for the wrong reason: {message}"
        );
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, bad);
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn move_needs_a_validity_proof() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let dir = tempfile::tempdir()?;
    let p = package(dir.path(), SOURCE)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, edits) = emit::generate(&root, "transfer_probe", &p, &BTreeMap::new(), &r)?;
    ensure!(edits.iter().any(|v| v["rule"] == "local union move"), "missing transfer edit");
    ensure!(fs::read_to_string(p.src.join("lib.rs"))? == SOURCE, "changed original");
    let out = Command::new("bazel").args(["build", "--jobs=2", &label]).current_dir(root).output()?;
    let log = String::from_utf8_lossy(&out.stderr);
    let diagnostics = log.lines().filter(|s| s.starts_with("error:")).collect::<Vec<_>>();
    ensure!(
        !out.status.success()
            && !diagnostics.is_empty()
            && diagnostics.iter().all(|s| s.starts_with("error: `transfer` has goals"))
            && log.contains("transmute_copy*-goal"),
        "expected only missing transfer proof of {label}: {log}"
    );
    println!("unproved by-value transfer refused {label}");
    Ok(())
}
