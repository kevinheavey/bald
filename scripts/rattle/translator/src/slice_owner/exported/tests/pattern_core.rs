//! Strict probe of the actual standalone matcher and bracket grammar.
//! Copy whole selected Rust items to an independent test-only crate.
//! This does not include the memchr-based LLVM normalizer, compiled sets,
//! or the rest of either crate. The full-graph driver has the same body.
use super::*;
use crate::emit;
use syn::Item;

fn items(source: &Path, names: &[&str]) -> Result<String> {
    let full = fs::read_to_string(source)?;
    let mut wanted = names.iter().copied().collect::<BTreeSet<_>>();
    let mut parts = String::new();
    for item in syn::parse_file(&full)?.items {
        let name = match &item {
            Item::Fn(f) => &f.sig.ident,
            Item::Enum(e) => &e.ident,
            _ => continue,
        };
        if names.iter().any(|&s| name == s) {
            ensure!(wanted.remove(name.to_string().as_str()), "duplicate item {name}");
            parts.push_str(&full[item.span().byte_range()]);
            parts.push('\n');
        }
    }
    ensure!(wanted.is_empty(), "missing items {wanted:?} from {}", source.display());
    Ok(parts)
}

fn isolated(tmp: &Path) -> Result<Package> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let g = graph::load(repo, &["bald-symbol-pattern".into()], false, &["--release".into()])?;
    let gnu = &g[&graph::root_key(&g, "bald-symbol-pattern")?];
    let llvm = &g[&graph::root_key(&g, "bald-llvm-glob")?];
    ensure!(
        gnu.edition == llvm.edition && gnu.features.is_empty() && llvm.features.is_empty(),
        "review matcher configuration"
    );
    let p = Package {
        src: tmp.join("src"),
        edition: gnu.edition.clone(),
        profile: gnu.profile.clone(),
        ..Package::default()
    };
    fs::create_dir_all(p.src.join("gnu"))?;
    fs::write(p.src.join("lib.rs"), "pub mod gnu;\npub mod llvm;\n")?;
    let body = items(
        &gnu.src.join("lib.rs"),
        &[
            "matches_glob",
            "matches_glob_bytes",
            "matches_wildcard_bytes",
            "glob_match",
            "ClassMatch",
            "match_class",
            "character_class_len",
            "class_byte",
        ],
    )?;
    fs::write(p.src.join("gnu.rs"), format!("pub mod bytes;\n{body}"))?;
    fs::write(p.src.join("gnu/bytes.rs"), items(&gnu.src.join("bytes.rs"), &["trim_list_space"])?)?;
    fs::write(p.src.join("llvm.rs"), items(&llvm.src.join("lib.rs"), &["has_wildcards", "class_len"])?)?;
    Ok(p)
}

#[test]
#[ignore = "strict stock Rattle build of the selected matcher items and a wide differential driver"]
fn strict_grammar() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = isolated(tmp.path())?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let id = "pattern_core";
    let (label, changes) = emit::generate(&root, id, &p, &BTreeMap::new(), &r)?;
    eprintln!("strict pattern library {label} changes {changes:?}");
    let fixture = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/symbol_core.rs"))?;
    let imports = "use bald_llvm_glob as llvm;\nuse bald_symbol_pattern as gnu;";
    ensure!(fixture.matches(imports).count() == 1, "changed symbol driver imports");
    let driver = tmp.path().join("driver.rs");
    fs::write(&driver, fixture.replace(imports, "use pattern_core::{gnu,llvm};"))?;
    crate::compare::run_units(&root, &[(id.into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing grammar driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["runs"]["rattle"][0]["stdout"]["newlines"] == 1319
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict pattern verdict"
    );
    eprintln!("strict pattern verdict {client} output {}", report["runs"]["rattle"][0]["stdout"]);
    Ok(())
}
