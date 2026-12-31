use super::*;
use crate::{emit, graph::Graph};
use std::{collections::BTreeMap, process::Command};

mod materialized;

const BODY: &str = r#"use std::arch::x86_64::{__m256i, _mm_sfence, _mm256_loadu_si256, _mm256_stream_si256};

#[target_feature(enable = "avx2")]
pub(super) fn send(out: &mut [u8], input: &[u8]) {
    if out.len()!=32 || input.len()!=32 || out.as_ptr().align_offset(32)!=0 { return; }
    // SAFETY: the input contains 32 bytes and the exclusive output
    // is 32-byte aligned. The caller checked the feature.
    let value = unsafe { _mm256_loadu_si256(input.as_ptr().cast::<__m256i>()) };
    unsafe { _mm256_stream_si256(out.as_mut_ptr().cast::<__m256i>(), value) };
    _mm_sfence();
}
"#;

const SOURCE: &str = r#"mod wide;
pub fn transfer(out:&mut [u8], input:&[u8])->bool{
    if input.len()==32 && std::is_x86_feature_detected!("avx2") {
        unsafe { wide::send(out,input); }
        return true;
    }
    false
}
#[cfg(test)] mod checks;
"#;
const OTHER: &str = r#"fn exercise(out:&mut [u8], input:&[u8]){
    if !std::is_x86_feature_detected!("avx2") { return; }
    unsafe { crate::wide::send(out,input); }
}
"#;

fn fixture(root: &Path) -> Result<Graph> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    fs::write(src.join("wide.rs"), BODY)?;
    fs::write(src.join("checks.rs"), OTHER)?;
    Ok(Graph::from([(
        "transmit".into(),
        Package {
            src,
            edition: "2024".into(),
            target_env: Some("gnu".into()),
            target_features: ["fxsr", "sse", "sse2"].map(|s| format!("target_feature=\"{s}\"")).into(),
            profile: json!({"debug_assertions":false,"overflow_checks":false,"opt_level":"3","panic":"unwind"}),
            ..Default::default()
        },
    )]))
}

#[test]
fn exact_body_and_both_callers_survive_isolation() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = fixture(root)?;
    let p = &g["transmit"];
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "transmit", p, &BTreeMap::new(), &r)?;
    let unit = root.join(label.trim_start_matches("//"));
    let edit = edits.iter().find(|e| e["rule"] == "native target feature module").context("missing native module")?;
    assert_eq!(edit["classification"], "foreign");
    assert_eq!(edit["feature"], "avx2");
    assert_eq!(edit["configurations"][0]["calls"].as_array().unwrap().len(), 1);
    assert_eq!(edit["configurations"][1]["calls"].as_array().unwrap().len(), 2);
    assert_eq!(fs::read_to_string(unit.join("cpu_host/wide.rs"))?, BODY);
    let src = unit.join("src");
    assert!(!src.join("wide.rs").exists());
    assert!(fs::read_to_string(src.join("wide.rt"))?.contains("pub(super) fn send("));
    let control = crate::identity::rust_control(&src, "transmit", p, &r)?.unwrap();
    assert_eq!(fs::read_to_string(control.path().join("src/wide.rs"))?, BODY);
    r.check_lints("transmit", p, &control.path().join("src"), true)?;
    assert_eq!(fs::read_to_string(p.src.join("wide.rs"))?, BODY);
    let shadow = root.join("tampered");
    fs::create_dir(&shadow)?;
    emit::copy(&src, &shadow.join("src"))?;
    emit::copy(&unit.join("cpu_host"), &shadow.join("cpu_host"))?;
    fs::copy(unit.join(MANIFEST), shadow.join(MANIFEST))?;
    assert!(crate::identity::rust_control(&shadow.join("src"), "transmit", p, &r)?.is_some());
    fs::write(shadow.join("cpu_host/wide.rs"), "")?;
    assert!(crate::identity::rust_control(&shadow.join("src"), "transmit", p, &r).is_err());
    Ok(())
}

#[test]
fn refuses_missing_guards_alias_escapes_and_context_dependent_modules() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path())?;
    let p = &g["transmit"];
    let r = Resolver::new(&g)?;
    for (file, source, reason) in [
        ("lib.rs", SOURCE.replace("avx2", "avx512f"), "enclosing avx2"),
        ("lib.rs", SOURCE.replace("wide::send(out,input);", "let f = wide::send; f(out,input);"), "escapes"),
        (
            "lib.rs",
            SOURCE.replace(
                "unsafe { wide::send(out,input); }",
                "let f = || unsafe { wide::send(out,input); }; let mut g=f; g();",
            ),
            "escapes",
        ),
        (
            "lib.rs",
            SOURCE.replace(
                "unsafe { wide::send(out,input); }",
                "struct Nested; impl Nested { fn run(out:&mut [u8],input:&[u8]) { unsafe { wide::send(out,input); } } }",
            ),
            "enclosing avx2",
        ),
        ("checks.rs", OTHER.replace("if !std::is_x86_feature_detected!(\"avx2\") { return; }", ""), "enclosing avx2"),
        ("checks.rs", OTHER.replace("{ return; }", "{ let _ = out.len(); }"), "enclosing avx2"),
        ("wide.rs", BODY.replace("_mm_sfence();", "let _ = module_path!(); _mm_sfence();"), "contains a macro"),
        ("wide.rs", BODY.replace("pub(super)", "pub"), "private, plain"),
        ("wide.rs", format!("{BODY}\nfn other(){{}}\n"), "one function"),
    ] {
        let dir = tempfile::tempdir()?;
        let src = dir.path().join("src");
        let original = fs::read_to_string(p.src.join(file))?;
        fs::write(p.src.join(file), source)?;
        emit::copy(&p.src, &src)?;
        let records = r.discover("transmit", p, &src)?;
        let error = stage(&src, "transmit", p, &r, &records).err().context("unsupported native use accepted")?;
        ensure!(error.to_string().contains(reason), "expected {reason}: {error:#}");
        fs::write(p.src.join(file), original)?;
    }
    Ok(())
}

fn with_dependency(root: &Path) -> Result<Graph> {
    let mut graph = fixture(root)?;
    let src = root.join("utility");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), "pub fn width() -> usize {32}\n")?;
    graph.insert(
        "utility".into(),
        Package { src, package_id: "path+file:///utility#0.1.0".into(), ..graph["transmit"].clone() },
    );
    graph.get_mut("transmit").unwrap().deps.insert("utility".into());
    fs::write(graph["transmit"].src.join("wide.rs"), BODY.replace("out.len()!=32", "out.len()!=utility::width()"))?;
    Ok(graph)
}

fn publish_dependency(root: &Path, g: &Graph) -> Result<BTreeMap<String, String>> {
    let r = Resolver::new(g)?;
    let mut labels = BTreeMap::new();
    for key in ["utility", "transmit"] {
        let (label, _) = emit::generate(root, key, &g[key], &labels, &r)?;
        labels.insert(key.to_owned(), label);
    }
    Ok(labels)
}

#[test]
fn rust_only_edge_leaves_cargo_and_provider_probe_intact() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = with_dependency(root)?;
    let labels = publish_dependency(root, &g)?;
    let dir = root.join(labels["transmit"].trim_start_matches("//"));
    let target = crate::probe::target_graph(root, &g, &labels)?;
    assert_eq!(g.len(), target.len());
    assert!(g["transmit"].deps.contains("utility"));
    assert!(target.contains_key("utility") && target["transmit"].deps.is_empty());
    let build = fs::read_to_string(dir.join("BUILD.bazel"))?;
    assert!(build.contains("deps = [\":cpu_module_dep\"]") && !build.contains(&labels["utility"]));
    assert_eq!(fs::read(dir.join("cpu_dep/lib.rs"))?, fs::read(g["utility"].src.join("lib.rs"))?);
    let mut report: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
    let dep = &mut report["host"]["dependency"];
    assert_eq!(dep["package"], "utility");
    assert_eq!(dep["native_only"]["checks"][0]["test"], false);
    assert_eq!(dep["native_only"]["checks"][1]["test"], true);
    dep["native_only"]["checks"] = json!([]);
    crate::save_json(&dir.join(MANIFEST), &report)?;
    assert!(crate::probe::target_graph(root, &g, &labels).is_err());
    // Even a consistently rehashed package cannot omit the test configuration.
    let label = format!("//bald_translated/{}/transmit", emit::hash(&dir)?);
    let other = root.join(label.trim_start_matches("//"));
    fs::create_dir_all(other.parent().unwrap())?;
    fs::rename(dir, &other)?;
    let mut changed = labels.clone();
    changed.insert("transmit".into(), label);
    let failed = crate::probe::target_graph(root, &g, &changed).unwrap_err();
    ensure!(failed.to_string().contains("inconsistent Rust-only"), "{failed:#}");
    Ok(())
}

#[test]
fn rejects_rust_only_edges_when_a_caller_still_needs_them() -> Result<()> {
    for (file, original, mode) in [("lib.rs", SOURCE, "test=false"), ("checks.rs", OTHER, "test=true")] {
        let tmp = tempfile::tempdir()?;
        let g = with_dependency(tmp.path())?;
        let revised = original.replacen("{", "{ let _ = utility::width();", 1);
        fs::write(g["transmit"].src.join(file), revised)?;
        let error = publish_dependency(tmp.path(), &g).unwrap_err();
        ensure!(
            format!("{error:#}").contains(&format!("utility also used outside native module, {mode}")),
            "{error:#}"
        );
    }
    Ok(())
}

#[test]
fn rejects_dependency_with_separate_storage() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = with_dependency(tmp.path())?;
    fs::write(g["utility"].src.join("lib.rs"), "pub static SIZE:usize=32; pub fn width()->usize{SIZE}")?;
    let error = publish_dependency(tmp.path(), &g).unwrap_err();
    ensure!(format!("{error:#}").contains("separate storage"), "{error:#}");
    Ok(())
}

const CLIENT: &str = r#"fn main() {
    let mut dst=vec![157u8;128];
    let mut inp=vec![0u8;128];
    for i in 0..128usize { inp[i]=(i*37+83) as u8; }
    let start=dst.as_ptr().align_offset(32)+32;
    for offset in 0..64usize {
        assert!(transmit::transfer(&mut dst[start..start+32], &inp[offset..offset+32]));
        assert_eq!(&dst[start..start+32], &inp[offset..offset+32]);
        for i in 0..start { assert_eq!(dst[i],157); }
        for i in start+32..128 { assert_eq!(dst[i],157); }
    }
}
"#;

#[test]
#[ignore = "links a stock Rattle client and executes guarded AVX2 stores"]
fn stock_rattle_transfers_both_slice_lengths_and_addresses() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path())?;
    let r = Resolver::new(&g)?;
    let p = &g["transmit"];
    let (label, _) = emit::generate(&root, "transmit", p, &BTreeMap::new(), &r)?;
    let inspect = |exe: &Path| -> Result<()> {
        let code = Command::new("llvm-objdump").args(["-d", "--demangle"]).arg(exe).output()?;
        ensure!(code.status.success(), "cannot inspect compiled module");
        let listing = String::from_utf8(code.stdout)?;
        let mut kernels = listing
            .split("\n\n")
            .filter(|block| block.lines().next().is_some_and(|line| line.ends_with("::wide::send>:")));
        let kernel = kernels.next().context("missing isolated AVX2 function")?;
        ensure!(kernels.next().is_none(), "multiple isolated AVX2 functions");
        let (stores, _) = kernel.split_once("sfence").context("missing fence in AVX2 function")?;
        ensure!(
            stores.lines().any(|line| line.contains("vmovntdq") && line.contains("%ymm")),
            "missing non-temporal AVX2 store before fence"
        );
        Ok(())
    };
    crate::compare::fixture::rust_client(tmp.path(), &p.src.join("lib.rs"), "transmit", CLIENT, b"")?;
    inspect(&tmp.path().join("caller"))?;
    crate::compare::fixture::linked_client(&root, &label, CLIENT, b"", "cc_deps=[],", inspect)
}
