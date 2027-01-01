//! Strict comparisons for self-contained subsets, separate from the
//! dependency graph. Keep the Cargo edition, release profile and complete
//! bodies. The verdict applies only to the items and driver in the label.
use super::*;
use crate::emit;

pub(super) fn compare(tmp: &Path, id: &str, p: &Package, source: &str, rows: u64) -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(&root, id, p, &BTreeMap::new(), &r)?;
    eprintln!("strict {id} library {label} changes {changes:?}");
    let driver = tmp.join("driver.rs");
    fs::write(&driver, source)?;
    compare_driver((&root, &r), (id, p, &label), tmp, &driver, rows)?;
    Ok(())
}

pub(super) fn compare_driver(
    (root, r): (&Path, &Resolver<'_>),
    (id, p, label): (&str, &Package, &str),
    tmp: &Path,
    driver: &Path,
    rows: u64,
) -> Result<Value> {
    compare_units((root, r), &[(id.into(), p, label)], tmp, driver, rows)
}

pub(super) fn compare_units(
    (root, r): (&Path, &Resolver<'_>),
    units: &[(String, &Package, &str)],
    tmp: &Path,
    driver: &Path,
    rows: u64,
) -> Result<Value> {
    crate::compare::run_units(root, units, driver, Default::default(), tmp, r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing client label")?;
    let outputs = root.join("bazel-bin");
    for (name, _, label) in units {
        let library = outputs.join(label.trim_start_matches("//")).join(name);
        ensure!(
            ["theorem", "tests.theorem", "typing"].iter().all(|ext| library.with_extension(ext).is_file()),
            "missing library verdict for {name}"
        );
    }
    let (id, _, _) = units.last().context("missing driver target")?;
    let exe = outputs.join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["runs"]["rattle"][0]["stdout"]["newlines"] == rows
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict {id} verdict"
    );
    eprintln!("strict {id} verdict {client} output {}", report["runs"]["rattle"][0]["stdout"]);
    Ok(report)
}

fn selected(key: &str, tmp: &Path) -> Result<(Package, PathBuf)> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let g = graph::load(repo, &[key.into()], false, &["--release".into()])?;
    let original = &g[&graph::root_key(&g, key)?];
    ensure!(original.features.is_empty(), "review selected features for {key}");
    let p = Package {
        src: tmp.join("src"),
        edition: original.edition.clone(),
        profile: original.profile.clone(),
        ..Package::default()
    };
    fs::create_dir_all(&p.src)?;
    Ok((p, original.src.clone()))
}

pub(super) fn fixture(name: &str) -> Result<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures").join(format!("{name}.rs"));
    Ok(fs::read_to_string(path)?)
}

#[test]
#[ignore = "strict stock Rattle verdict for the unedited GNU implicit version lexer module"]
fn implicit_version_bytes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (p, src) = selected("bald-version-script-lex", tmp.path())?;
    fs::copy(src.join("implicit.rs"), p.src.join("implicit.rs"))?;
    fs::write(p.src.join("lib.rs"), "pub mod implicit;\n")?;
    let rust = fixture("version_implicit")?;
    let import = "use bald_version_script_lex::implicit::";
    ensure!(rust.matches(import).count() == 1, "changed lexer driver imports");
    compare(tmp.path(), "lex_core", &p, &rust.replace(import, "use lex_core::implicit::"), 1349)
}

#[test]
#[ignore = "strict verdict for the selected COFF ordering and packing functions"]
fn coff_suffix_order() -> Result<()> {
    use syn::{Item, spanned::Spanned};
    let tmp = tempfile::tempdir()?;
    let (p, src) = selected("bald-coff-tail-merge", tmp.path())?;
    let original = fs::read_to_string(src.join("lib.rs"))?;
    let mut names = BTreeSet::from(["name_key", "compare", "pack", "reversed_cmp"]);
    let mut out = String::new();
    let mut seen = (0, 0);
    for item in syn::parse_file(&original)?.items {
        let body = item.span().byte_range();
        let mut piece = original[body.clone()].to_owned();
        let public = match item {
            Item::Fn(f) if names.remove(f.sig.ident.to_string().as_str()) => f.sig.fn_token.span,
            Item::Type(t) if t.ident == "Name" => {
                seen.0 += 1;
                t.type_token.span
            }
            Item::Use(_) if piece == "use std::cmp::Ordering;" => {
                seen.1 += 1;
                out.push_str(&piece);
                out.push('\n');
                continue;
            }
            _ => continue,
        };
        // Only visibility changes in this isolated test crate.
        piece.insert_str(public.byte_range().start - body.start, "pub ");
        out.push_str(&piece);
        out.push('\n');
    }
    ensure!(names.is_empty() && seen == (1, 1), "missing selected COFF items");
    fs::write(p.src.join("lib.rs"), out)?;
    compare(tmp.path(), "coff_core", &p, &fixture("coff_order")?, 255)
}

// Isolate byte classifiers without compiling a different path through the
// parallel scanner. Expose the original private constants and functions.
fn expose(file: &Path, names: &[&str]) -> Result<String> {
    use syn::{Item, spanned::Spanned};
    let mut remaining = names.iter().copied().collect::<BTreeSet<_>>();
    let source = fs::read_to_string(file)?;
    let mut out = String::new();
    for item in syn::parse_file(&source)?.items {
        let (name, token) = match &item {
            Item::Fn(f) => (&f.sig.ident, f.sig.fn_token.span),
            Item::Const(c) => (&c.ident, c.const_token.span),
            _ => continue,
        };
        if remaining.remove(name.to_string().as_str()) {
            let span = item.span().byte_range();
            out.push_str(&source[span.start..token.byte_range().start]);
            out.push_str("pub ");
            out.push_str(&source[token.byte_range().start..span.end]);
            out.push('\n');
        }
    }
    ensure!(remaining.is_empty(), "missing selected lexer items {remaining:?}");
    Ok(out)
}

#[test]
#[ignore = "strict stock Rattle verdict for the version script run and export-list scanners"]
fn version_byte_runs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (p, src) = selected("bald-version-script-lex", tmp.path())?;
    let bytes = expose(
        &src.join("lib.rs"),
        &[
            "SPECIAL",
            "GNU_PATTERN_SPECIAL",
            "IMPLICIT_SPECIAL",
            "LLD_PATTERN_SPECIAL",
            "TAG_SPECIAL",
            "plain_run_end",
            "gnu_colons",
        ],
    )?;
    let exports = expose(&src.join("export_list.rs"), &["space", "name_byte", "skip", "expect"])?;
    fs::copy(src.join("implicit.rs"), p.src.join("implicit.rs"))?;
    fs::write(p.src.join("export_list.rs"), exports)?;
    fs::write(p.src.join("lib.rs"), format!("pub mod implicit;\npub mod export_list;\n{bytes}"))?;
    compare(tmp.path(), "lex_bytes", &p, &fixture("version_bytes")?, 271)
}
