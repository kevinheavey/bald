//! Both sides of this test are optimized Rust. Isolate the byte rules
//! from such later, Rattle-only changes as the vector import facade.
use super::*;
use crate::graph::{Graph, TARGET, ident};
use std::process::{Command, Output};

const CASES: &[(&str, &[&str], usize)] = &[
    ("byte_strings", &["bstr"], 3202),
    ("byte_owners", &["bstr"], 1048),
    ("symbol_patterns", &["bald_symbol_pattern"], 3010),
    ("version_scripts", &["bald_version_script", "bald_version_script_lex"], 939),
    (
        "version_words",
        &[
            "bald_symbol_pattern",
            "bald_version_collating",
            "bald_version_script_exact",
            "bald_version_script_lex",
            "bald_version_script_parse",
            "bald_version_script_quoted",
            "bald_version_wildcards",
        ],
        2332,
    ),
    ("coff_tail_merge", &["bald_coff_tail_merge", "bald_par"], 11),
    ("pe_tables", &["bald_pe_export", "bald_pe_import"], 139),
    ("coff_import_names", &["bald_coff_archive"], 2115),
];

fn checked(c: &mut Command) -> Result<()> {
    let out = c.output()?;
    ensure!(out.status.success(), "{c:?}: {}", String::from_utf8_lossy(&out.stderr));
    Ok(())
}

fn search(dir: &Path) -> String {
    format!("dependency={}", dir.display())
}
fn externs(dir: &Path, libs: &[&str]) -> Vec<String> {
    libs.iter().map(|id| format!("{id}={}", dir.join(format!("lib{id}.rlib")).display())).collect()
}

fn check_case(dir: &Path, libraries: &[&str], source: &Path) -> Result<Output> {
    let executable = dir.join("fixture");
    let mut rustc = Command::new("rustc");
    rustc.args(["--target", TARGET, "--edition=2024", "--crate-name", "driver_compare", "-O", "-L", &search(dir)]);
    for arg in externs(dir, libraries) {
        rustc.arg("--extern").arg(arg);
    }
    checked(rustc.arg(source).arg("-o").arg(&executable))?;
    let out = Command::new(executable).output()?;
    ensure!(
        out.status.success() && !out.stdout.is_empty(),
        "failed byte fixture {}: {}",
        source.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(out)
}

fn labels_with_views(
    root: &Path,
    graph: &Graph,
    order: &[String],
    r: &Resolver<'_>,
    original: &Path,
    projected: &Path,
) -> Result<BTreeMap<String, String>> {
    let provider = graph::root_key(graph, "bstr@1.13.1")?;
    ensure!(graph[&provider].features == ["alloc", "std"], "unexpected bstr features");
    let mut affected = BTreeSet::new();
    let mut labels = BTreeMap::new();
    for name in order {
        let p = &graph[name];
        let id = ident(name);
        checked(&mut crate::compare::reference_library(original, &search(original), &id, p, r)?)?;
        if name != &provider && p.deps.is_disjoint(&affected) {
            let lib = format!("lib{id}.rlib");
            fs::hard_link(original.join(&lib), projected.join(&lib))?;
            labels.insert(name.clone(), format!("//reference/{id}"));
            continue;
        }
        let label = format!("//byte_views/{id}");
        let src = root.join(label.trim_start_matches("//")).join("src");
        fs::create_dir_all(src.parent().unwrap())?;
        crate::emit::copy(&p.src, &src)?;
        let mut edits = vec![];
        if name == &provider {
            r.supply_tests(&id, p)?;
            let rows = r.discover(&id, p, &src)?;
            let change = super::super::super::apply(&src, &id, p, r, &rows)?.context("missing byte provider")?;
            edits.push(change);
            let rows = r.discover(&id, p, &src)?;
            let inputs = crate::borrow_input::apply(&src, &id, p, r, &rows)?.context("missing borrowed inputs")?;
            ensure!(inputs["parameters"] == 13, "missing selected generic byte inputs: {inputs}");
            edits.push(inputs);
        }
        overlay::apply((root, &labels), &src, &id, p, r, (None, None), &edits)
            .with_context(|| format!("byte metadata for {name}"))?;
        let mut stage = p.clone();
        stage.src = src;
        checked(&mut crate::compare::reference_library(projected, &search(projected), &id, &stage, r)?)?;
        labels.insert(name.clone(), label);
        affected.insert(name.clone());
    }
    for name in [
        "bald-symbol-pattern",
        "bald-version-script",
        "bald-version-script-lex",
        "bald-version-script-parse",
        "bald-version-script-quoted",
        "bald-version-collating",
        "bald-version-wildcards",
        "bald-version-script-exact",
        "bald-coff-tail-merge",
        "bald-pe-export",
        "bald-pe-import",
        "bald-coff-archive",
    ] {
        ensure!(affected.contains(name), "untested byte consumer {name}");
    }
    eprintln!("{} Rust libraries in byte-string graph", affected.len());
    Ok(labels.into_iter().map(|(key, label)| (ident(&key), label)).collect())
}

#[test]
#[ignore = "requires all locked release dependencies, upstream test metadata and rustc-dev"]
fn byte_overlay_vs_original_rust() -> Result<()> {
    let translator = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = translator.ancestors().nth(3).unwrap();
    let roots =
        ["bald-version-script", "bald-coff-tail-merge", "bald-pe-export", "bald-pe-import", "bald-coff-archive"]
            .map(String::from);
    let flags = vec!["--release".into()];
    let mut graph = graph::load(repo, &roots, false, &flags)?;
    crate::script::collect(repo, &mut graph, &roots, false, &flags)?;
    let order = graph::order(&graph);
    let r = Resolver::for_translation(&graph, &order)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let [original, projected, src] = ["original", "projected", "src"].map(|s| root.join(s));
    for dir in [&original, &projected, &src] {
        fs::create_dir(dir)?;
    }
    let labels = labels_with_views(root, &graph, &order, &r, &original, &projected)?;
    for &(fixture, libs, lines) in CASES {
        let source = translator.join("fixtures").join(format!("{fixture}.rs"));
        let before = check_case(&original, libs, &source)?;
        let client = src.join("main.rs");
        fs::copy(&source, &client)?;
        let linked = libs.iter().map(|&id| (id, labels[id].as_str())).collect::<Vec<_>>();
        let args = externs(&original, libs);
        crate::forward::client(root, &linked, &args, &search(&original), &src, &r)?;
        let after = check_case(&projected, libs, &client)?;
        ensure!(
            before == after,
            "{fixture} differs at byte {:?}",
            before.stdout.iter().zip(&after.stdout).position(|(a, b)| a != b)
        );
        ensure!(before.stdout.iter().filter(|&&c| c == b'\n').count() == lines, "changed {fixture} coverage");
        let warnings = if fixture == "version_words" { 300 } else { 0 };
        ensure!(before.stderr.iter().filter(|&&c| c == b'\n').count() == warnings, "changed {fixture} warnings");
        eprintln!("{fixture}: {lines} rows, {warnings} warning lines {}", digest_bytes(&before.stdout));
    }
    Ok(())
}
