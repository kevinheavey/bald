use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
pub fn available() -> bool {
    std::is_x86_feature_detected!("avx2")
}
macro_rules! define {
    ($f:ident) => {
        #[target_feature(enable = "sse2", enable = "avx2")]
        #[inline]
        unsafe fn $f(a:u32)->u32 { a.wrapping_add(1) }
    };
}
define!(check);
define!(another);
#[target_feature(enable = "sse2")]
pub unsafe fn call(a:u32)->u32 {
    if available() {
        unsafe { check(another(a)) }
    } else { a }
}
"#;

fn graph(root: &Path, code: &str) -> Result<Graph> {
    let src = root.join("source/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Graph::from([("dispatch".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

#[test]
fn active_private_macro_and_standard_detection() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = graph(root, SOURCE)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "dispatch", &g["dispatch"], &BTreeMap::new(), &r)?;
    let unit = root.join(label.trim_start_matches("//"));
    let code = fs::read_to_string(unit.join("src/lib.rs"))?;
    assert!(code.contains(r#"::rt_cpu::detected!("avx2")"#));
    assert!(!code.contains("target_feature"));
    assert!(code.contains("#[inline]"));
    assert_eq!(code.len(), SOURCE.len());
    let edit = edits.iter().find(|e| e["rule"] == "x86-64 target features").context("missing CPU edit")?;
    let sites = edit["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 3);
    assert_eq!(
        sites.iter().find(|s| s["kind"] == "private macro attribute").unwrap()["owners"].as_array().unwrap().len(),
        2
    );
    assert_eq!(edit["classification"], "foreign");
    assert_eq!(edit["archive"]["undefined"], json!([]));
    assert_eq!(edit["archive"]["symbols"].as_object().unwrap().len(), 5);
    assert_eq!(
        edit["archive"]["definitions"],
        json!({"bald_cpu_avx2":"native.o","bald_cpu_ssse3":"native.o","bald_cpu_avx512f":"native.o"})
    );
    let support = crate::support::libraries(root, &unit)?;
    assert_eq!(support.len(), 1);
    assert_eq!(support[0].name, NAME);
    let (again, archive) = native::publish(root)?;
    assert_eq!(again, support[0].label);
    assert_eq!(archive, edit["archive"]);
    Ok(())
}

#[test]
fn baseline_alone_requires_no_library() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let code = r#"#[target_feature(enable="sse2,ssse3,avx2")] pub unsafe fn compute(x:i32)->i32{x}"#;
    let g = graph(tmp.path(), code)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(tmp.path(), "dispatch", &g["dispatch"], &BTreeMap::new(), &r)?;
    let unit = tmp.path().join(label.trim_start_matches("//"));
    assert!(crate::support::libraries(tmp.path(), &unit)?.is_empty());
    assert_eq!(edits.last().unwrap()["classification"], "experimental");
    assert_eq!(fs::read_to_string(unit.join("src/lib.rs"))?.trim_start(), "pub unsafe fn compute(x:i32)->i32{x}");
    Ok(())
}

#[test]
fn reject_foreign_features_and_opaque_uses() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = graph(root, SOURCE)?;
    let p = &g["dispatch"];
    let r = Resolver::new(&g)?;
    for (code, reason) in [
        (SOURCE.replace(r#"enable = "avx2""#, r#"enable = "avx512f""#), "does not handle target feature avx512f"),
        // BMI2 belongs to x86-64-v3 even though this translator does not
        // yet check it. Avoid claiming that the backend cannot support it.
        (SOURCE.replace(r#"enable = "avx2""#, r#"enable = "bmi2""#), "does not handle target feature bmi2"),
        (SOURCE.replace("pub unsafe fn call", "pub fn call"), "ordinary unsafe"),
        (SOURCE.replace("macro_rules!", "#[macro_export] macro_rules!"), "exported"),
        (SOURCE.replace(r#"!("avx2")"#, r#"!("bmi1")"#), "unsupported dynamic"),
        (format!("{SOURCE}\n#[cfg(test)] #[target_feature(enable=\"avx2\")] unsafe fn other(){{}}"), "cfg(test)"),
    ] {
        fs::write(p.src.join("lib.rs"), code)?;
        let Err(error) = apply(root, &p.src, "dispatch", p, &r) else { panic!("missing rejection for {reason}") };
        assert!(format!("{error:#}").contains(reason), "{error:#}");
    }
    Ok(())
}

const BRANCHED: &str = r#"
macro_rules! select {
    () => {{
        #[target_feature(enable="avx2")]
        #[cfg(target_arch="x86_64")]
        unsafe fn wide()->u8 { 2 }
        if is_x86_feature_detected!("avx2") {
            unsafe { wide() }
        } else if is_x86_feature_detected!("ssse3") {
            3
        } else if is_x86_feature_detected!("sse2") { 1 } else { 0 }
    }};
}
pub fn x()->u8 { select!() }
pub fn y()->u8 { select!() }
"#;

#[test]
fn direct_conditions_in_a_private_transcriber() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = graph(root, BRANCHED)?;
    g.get_mut("dispatch").unwrap().target_features.push(r#"target_feature="sse2""#.into());
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "dispatch", &g["dispatch"], &BTreeMap::new(), &r)?;
    let code = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(code.len(), BRANCHED.len());
    assert_eq!(code.lines().count(), BRANCHED.lines().count());
    assert!(code.contains(r#"if ::rt_cpu::detected!("avx2")"#));
    assert!(code.contains(r#"if ::rt_cpu::detected!("ssse3")"#));
    assert!(code.contains("else if true "));
    assert!(code.contains("else { 0 }"));
    let report = changes.iter().find(|edit| edit["rule"] == "x86-64 target features").unwrap();
    assert_eq!(report["sse2"]["sites"], 1);
    assert_eq!(report["sse2"]["mir_opt_level"], 1);
    let sites = report["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 4);
    for row in sites {
        if row["kind"] == "private macro attribute" {
            continue;
        }
        assert_eq!(row["owners"], json!(["::x", "::y"]));
        assert_eq!(row["macro_definition"], BRANCHED.find("select").unwrap());
    }
    Ok(())
}

#[test]
fn ssse3_alone_keeps_runtime_detection() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let code = SOURCE.replace("avx2", "ssse3");
    let g = graph(tmp.path(), &code)?;
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(tmp.path(), "dispatch", &g["dispatch"], &BTreeMap::new(), &r)?;
    let unit = tmp.path().join(label.trim_start_matches("//"));
    let result = fs::read_to_string(unit.join("src/lib.rs"))?;
    assert_eq!(code.len(), result.len());
    assert!(result.contains(r#"::rt_cpu::detected!("ssse3")"#));
    assert!(!result.contains("target_feature"));
    let edit = changes.iter().find(|edit| edit["rule"] == "x86-64 target features").unwrap();
    assert_eq!(edit["classification"], "foreign");
    assert!(edit["sites"].as_array().unwrap().iter().any(|site| site["kind"] == "std SSSE3 detection"));
    assert_eq!(crate::support::libraries(tmp.path(), &unit)?[0].name, NAME);
    Ok(())
}

#[test]
fn separate_cpu_modules_need_disjoint_compiler_inputs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let source = "#[cfg(not(test))] pub mod runtime;\n#[cfg(test)] pub mod checks;\n";
    let graph = graph(tmp.path(), source)?;
    let package = &graph["dispatch"];
    let r = Resolver::new(&graph)?;
    for (name, feature) in [("checks", "ssse3"), ("runtime", "avx2")] {
        fs::write(
            package.src.join(format!("{name}.rs")),
            format!(r#"pub fn active()->bool{{std::is_x86_feature_detected!("{feature}")}}"#),
        )?;
    }
    let generate = || emit::generate(tmp.path(), "dispatch", package, &BTreeMap::new(), &r);
    let (label, edits) = generate()?;
    let dir = tmp.path().join(label.trim_start_matches("//")).join("src");
    let edit = edits.iter().find(|e| e["rule"] == "x86-64 target features").unwrap();
    let scoped = edit["configuration_specific_files"].as_array().unwrap();
    assert_eq!(scoped.len(), 2);
    for (record, (file, only)) in scoped.iter().zip([("checks.rs", "test"), ("runtime.rs", "library")]) {
        assert_eq!(record["file"], file);
        assert_eq!(record["only"], only);
        assert_eq!(record["sites"], 1);
        assert_eq!(record["evidence"], "compiler inputs");
    }
    assert!(fs::read_to_string(dir.join("checks.rs"))?.contains(r#"::rt_cpu::detected!("ssse3")"#));
    assert!(fs::read_to_string(dir.join("runtime.rs"))?.contains(r#"::rt_cpu::detected!("avx2")"#));
    // Even though only tests compile the query, the other build can
    // observe the file's bytes. The edit must be refused before writing.
    fs::write(
        package.src.join("lib.rs"),
        format!("{source}#[cfg(not(test))] pub const CODE: &[u8]=include_bytes!(\"checks.rs\");\n"),
    )?;
    let error = generate().unwrap_err();
    ensure!(format!("{error:#}").contains("shared or untracked file"), "{error:#}");
    Ok(())
}

#[test]
fn static_sse2_does_not_add_a_foreign_call() -> Result<()> {
    let src = r#"pub fn test()->bool { std::is_x86_feature_detected!("sse2") }"#;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = graph(root, src)?;
    let mut p = g["dispatch"].clone();
    let r = Resolver::new(&g)?;
    let error = apply(root, &p.src, "dispatch", &p, &r).unwrap_err();
    assert!(error.to_string().contains("Cargo's selected baseline"), "{error:#}");
    drop(r);
    p.target_features.push(r#"target_feature="sse2""#.into());
    g.insert("dispatch".into(), p.clone());
    let r = Resolver::new(&g)?;
    let (label, _) = emit::generate(root, "dispatch", &p, &BTreeMap::new(), &r)?;
    let dir = root.join(label.trim_start_matches("//"));
    assert!(crate::support::libraries(root, &dir)?.is_empty());
    assert!(fs::read_to_string(dir.join("src/lib.rs"))?.contains("{ true "));
    Ok(())
}

#[test]
fn local_item_macro_may_call_a_closure_once() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let source = r#"
macro_rules! exercise {
    ($test:ident, $n:expr, $run:expr) => {
       #[test]
       fn $test() { let mut sink=$n; $run(&mut sink); }
    };
}
exercise!(example,0u32, |n:&mut u32| {
    if std::is_x86_feature_detected!("ssse3") { *n+=1; }
});
pub fn main_path()->bool{ std::is_x86_feature_detected!("avx2") }
"#;
    let g = graph(tmp.path(), source)?;
    let p = &g["dispatch"];
    let r = Resolver::new(&g)?;
    let run = |text: &str| {
        fs::write(p.src.join("lib.rs"), text)?;
        emit::generate(tmp.path(), "dispatch", p, &BTreeMap::new(), &r)
    };
    // The rule also requires an explicit test-only region, independently
    // of the item macro's generated #[test] function.
    assert!(run(source).is_err());
    let guarded = source
        .replace("macro_rules!", "#[cfg(test)] mod items { macro_rules!")
        .replace("pub fn main_path", "} pub fn main_path");
    let (label, changes) = run(&guarded)?;
    let report = changes.iter().find(|e| e["rule"] == "x86-64 target features").unwrap();
    assert!(report["sites"].as_array().unwrap().iter().any(|s| s["closure_argument"] == true));
    let result = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(result.contains(r#"if ::rt_cpu::detected!("ssse3")"#));
    for bad in [
        guarded.replace("$run(&mut sink);", "$run(&mut sink); $run(&mut sink);"),
        guarded.replace("$run(&mut sink);", "$run(&mut sink); let _ = stringify!($run);"),
        guarded.replace("macro_rules!", "#[macro_export] macro_rules!"),
    ] {
        let error = run(&bad).unwrap_err();
        ensure!(format!("{error:#}").contains("direct CPU"), "{error:#}");
    }
    Ok(())
}

#[test]
fn no_opaque_or_exported_cpu_tests() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = graph(root, BRANCHED)?;
    let p = &g["dispatch"];
    let r = Resolver::new(&g)?;
    let call = r#"is_x86_feature_detected!("avx2")"#;
    let wrapped = format!(
        r#"macro_rules! other {{($input:expr)=>{{ ($input, stringify!($input)).0 }} }}
        pub fn f()->bool{{other!({call})}}"#
    );
    let exported = BRANCHED.replace("macro_rules!", "#[macro_export] macro_rules!");
    let partial = BRANCHED.replace(&format!("if {call}"), &format!("if {call} && x()==0"));
    for (input, why) in [(exported, "exported"), (wrapped, "direct CPU"), (partial, "direct CPU")] {
        fs::write(p.src.join("lib.rs"), &input)?;
        let error = apply(root, &p.src, "dispatch", p, &r).unwrap_err();
        assert!(format!("{error:#}").contains(why), "{error:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, input);
    }
    Ok(())
}
