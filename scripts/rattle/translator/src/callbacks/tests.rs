use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const FIXTURE: &str = include_str!("../../fixtures/reach/callbacks.rs");

const BASIC: &str = r#"
struct Functions { value: fn() -> usize }
fn width<T>() -> usize { core::mem::size_of::<T>() }
fn promoted<T: Send + Sync + 'static>() -> &'static Functions {
    let table = &Functions { value: width::<T> };
    table
}
pub fn run() -> usize { (promoted::<i32>().value)() }
"#;

#[test]
fn require_complete_private_dispatch() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let run = |text: &str| -> Result<String> {
        let temp = tempfile::tempdir()?;
        let src = temp.path().join("src");
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), text)?;
        let pkg = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
        let valid = stage(&src, "promo", &pkg, &r)?;
        valid.publish(&src, "promo")?;
        Ok(fs::read_to_string(src.join("lib.rs"))?)
    };
    let valid = run(BASIC)?;
    assert!(valid.contains("::Stamp<__RattleFunctionsSite0<T>>"));
    assert!(valid.contains("width::<T>()"));
    assert!(valid.contains("(promoted::<i32>()).methods().value()"));
    let reject = |text: &str, why: &str| -> Result<()> {
        let err = run(text).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
        Ok(())
    };
    reject(&BASIC.replace("struct Functions", "#[repr(C)] struct Functions"), "explicit representation")?;
    reject(&BASIC.replace("struct Functions", "pub struct Functions"), "public callback")?;
    reject(
        &BASIC
            .replace("fn() -> usize", "extern \"system\" fn() -> usize")
            .replace("fn width", "extern \"system\" fn width"),
        "no private callback tables",
    )?;
    reject(
        &BASIC
            .replace("fn() -> usize", "extern \"Rust\" fn() -> usize")
            .replace("fn width", "extern \"Rust\" fn width"),
        "callback ABI",
    )?;
    reject(&BASIC.replace("value: width::<T>", "value: { let _=width::<T>(); width::<T> }"), "direct function item")?;
    reject(
        &BASIC
            .replace("value: width::<T>", "value: CHOSEN")
            .replace("let table", "const CHOSEN: fn() -> usize=width::<u8>; let table"),
        "direct Rust function item",
    )?;
    reject(&format!("{BASIC} fn leak()->fn()->usize{{promoted::<i32>().value}}"), "direct calls")?;
    reject(&format!("{BASIC} fn len()->usize{{core::mem::size_of::<Functions>()}}"), "unaccounted use")?;
    reject(
        &format!("{BASIC} fn name()->&'static str{{core::any::type_name::<&'static Functions>()}}"),
        "unaccounted use",
    )?;
    for observe in [
        "fn leak()->bool { core::ptr::eq(promoted::<u8>(), promoted::<u16>()) }",
        "fn probe<T>(_:T){} fn leak(){probe(promoted::<i32>())}",
        "fn leak()->impl Copy{promoted::<u8>()}",
        "fn leak(){let p = promoted::<u8>(); let _n = p as *const _ as usize;}",
        "fn leak(){let (p,) = (promoted::<i32>(),);}",
        "fn leak(){let Functions { value } = promoted::<u8>();}",
    ] {
        reject(&format!("{BASIC} {observe}"), "callback reference escapes")?;
    }
    reject(&format!("{BASIC} mod __rattle_callback{{}}"), "helper collision")?;
    reject(&format!("{BASIC} #[cfg(test)] fn extra()->usize{{(promoted::<u8>().value)()}}"), "differ in test mode")?;
    reject(
        &BASIC.replace(" -> &'static Functions", " -> & 'b Functions").replace("fn promoted<T", "fn promoted<'b, T"),
        "only type parameters",
    )?;
    Ok(())
}

#[test]
fn recheck_rejects_changed_callback_and_generic_argument() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    fs::create_dir(&src)?;
    let lib = src.join("lib.rs");
    fs::write(&lib, format!("{BASIC}\nfn depth<T>()->usize{{0}}"))?;
    let pkg = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let pass = stage(&src, "promo", &pkg, &r)?;
    let checked = &pass.files[Path::new("lib.rs")];
    let validated = fs::read_to_string(&lib)?;
    for other in ["depth::<T>()", "width::<u8>()"] {
        fs::write(&lib, validated.replace("width::<T>()", other))?;
        let next = evidence::inventory(&src, &r.callback_tables("promo", &pkg, &src, pkg.test)?)?;
        let err = validate_targets(&checked.targets, &checked.reads, &next[Path::new("lib.rs")]).unwrap_err();
        ensure!(err.to_string().contains("callback target or substitutions changed"), "unexpected error: {err}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn verified_dispatch_matches_native() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    fs::create_dir(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, FIXTURE)?;
    let exe = temp.path().join("original");
    ensure!(
        Command::new("rustc")
            .args(["--edition=2024", "--test", "-O"])
            .arg(&file)
            .arg("-o")
            .arg(&exe)
            .status()?
            .success(),
        "original callback test compile"
    );
    ensure!(Command::new(exe).status()?.success(), "original callback test");
    let pkg = Package { src, test: true, edition: "2024".into(), ..Default::default() };
    let (root, _) = crate::staging::workspace()?;
    let (label, edits) = emit::generate(&root, "cb_fixture", &pkg, &BTreeMap::new(), &r)?;
    let table = edits.iter().find(|e| e["rule"] == "callback tables").context("no callback translation")?;
    assert_eq!(table["calls"], 4);
    assert_eq!(table["bindings"], 8);
    assert_eq!(table["slots"], 4);
    assert_eq!(table["promotions"], 2);
    assert_eq!(table["references"], 9);
    assert_eq!(fs::read_to_string(&file)?, FIXTURE);
    let package = root.join(label.trim_start_matches("//"));
    let text = fs::read_to_string(package.join("src/lib.rs"))?;
    assert!(text.contains(
        "unsafe fn select<'__rattle_arg>(&self, __rattle_arg0: Pair<'__rattle_arg, u8>) -> &'__rattle_arg u8"
    ));
    assert_eq!(text.matches(".methods().").count(), 4);
    assert_eq!(text.matches("::Pick::<").count(), 2);
    assert!(!text.contains("type Before ="));
    ensure!(
        Command::new("bazel")
            .current_dir(&root)
            .args(["test", "--jobs=2", "--test_output=all", &format!("{label}:check")])
            .status()?
            .success(),
        "Rattle callback test"
    );
    let log =
        fs::read_to_string(root.join("bazel-testlogs").join(label.trim_start_matches("//")).join("check/test.log"))?;
    ensure!(
        log.contains("table_layout_and_targets") && log.contains("1 passed, 0 failed"),
        "missing translated callback test: {log}"
    );
    println!("callback fixture {} {label}", crate::reports::digest_bytes(FIXTURE.as_bytes()));
    Ok(())
}
#[test]
fn c_and_mixed_calling_conventions_keep_their_storage() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    fs::create_dir(&src)?;
    let text = r#"
        type Invoke = unsafe extern "C" fn(i32)->i32;
        struct Api { operation:Invoke }
        struct Other { operation:extern "C" fn(f64)->f64 }
        struct Mixed { call: Invoke, count: fn() -> usize }
        fn count()->usize {2}
        fn run(invoke: Invoke, g:extern "C" fn(f64)->f64){
            let a=Api {operation:invoke};
            let b=Other {operation:g};
            let m=Mixed {call:invoke,count};
            unsafe{ (a.operation)(1); (m.call)(2); }
            (b.operation)(7.0);
            (m.count)();
        }
    "#;
    fs::write(src.join("lib.rs"), text)?;
    let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let graph = crate::graph::Graph::from([("indirect".into(), p)]);
    let r = Resolver::new(&graph)?;
    for test in [false, true] {
        let facts = r.discover_mode("indirect", &graph["indirect"], &src, test)?;
        assert!(facts.lines().any(|row| row.starts_with("cb_new\t")));
        assert!(!facts.lines().any(|row| row.starts_with("cb_table\t")));
        assert!(evidence::inventory(&src, &facts)?.values().all(|item| item.tables.is_empty()));
    }
    Ok(())
}
