//! A strict multi-library experiment. Keep the complete PE definition
//! library and the original data types and methods it uses. Leave the COFF
//! parser and its error dependency in the full application experiment.
use super::super::{differential, standalone};
use super::*;

fn select(src: &Path, types: &[&str], methods: &[&str], request: bool) -> Result<String> {
    let text = fs::read_to_string(src.join("lib.rs"))?;
    let mut declarations = types.iter().copied().collect::<BTreeSet<_>>();
    let mut implementations = methods.iter().copied().collect::<BTreeSet<_>>();
    let mut counts = (0, 0, 0);
    let mut out = String::new();
    for item in syn::parse_file(&text)?.items {
        let span = item.span().byte_range();
        let mut piece = text[span.clone()].to_owned();
        match &item {
            Item::Struct(s) if declarations.remove(s.ident.to_string().as_str()) => (),
            Item::Enum(e) if declarations.remove(e.ident.to_string().as_str()) => (),
            Item::Impl(i) if i.trait_.is_none() && implementations.remove(&text[i.self_ty.span().byte_range()]) => {
                for method in &i.items {
                    // Only this constructor uses anyhow::bail. Keep the GNU
                    // constructor and every method of the records verbatim.
                    if matches!(method,syn::ImplItem::Fn(f) if f.sig.ident=="strict") {
                        ensure!(request && counts.0 == 0, "unexpected constructor");
                        counts.0 += 1;
                        let remove = method.span().byte_range();
                        piece.replace_range(remove.start - span.start..remove.end - span.start, "");
                    }
                }
            }
            Item::Use(_)
                if piece.starts_with("use bstr::")
                    || (request
                        && (piece.starts_with("use bald_pe_write_types::")
                            || piece == "use std::num::NonZeroU16;")) =>
            {
                counts.1 += 1
            }
            Item::Const(_) if request && piece.contains("size_of::<ExportRequest>") => counts.2 += 1,
            Item::Fn(f) if types.is_empty() && f.sig.ident == "node_name_bytes" => counts.1 += 1,
            _ => continue,
        }
        out.push_str(&piece);
        out.push('\n');
    }
    ensure!(
        declarations.is_empty() && implementations.is_empty() && counts == if request { (1, 3, 1) } else { (0, 1, 0) },
        "review selected policy items {counts:?}"
    );
    Ok(out)
}

fn package(tmp: &Path, id: &str, source: &Package, deps: &[&str]) -> Result<Package> {
    ensure!(source.features.is_empty(), "review release features on {id}");
    let p = Package {
        src: tmp.join(id).join("src"),
        edition: source.edition.clone(),
        profile: source.profile.clone(),
        deps: deps.iter().map(|s| (*s).into()).collect(),
        ..Default::default()
    };
    fs::create_dir_all(&p.src)?;
    Ok(p)
}

#[test]
#[ignore = "requires stock verdicts for borrowed and owned names across the PE and version policy APIs"]
fn strict_policy_names() -> Result<()> {
    const WRITE: &str = "bald-pe-write-types";
    const REQUEST: &str = "bald-pe-export-request";
    const DEF: &str = "bald-pe-definition-types";
    const QUOTE: &str = "bald-version-script-quoted";
    let release = differential::release_graph()?;
    let tmp = tempfile::tempdir()?;
    let selected = |name| -> Result<&Package> { Ok(&release[&graph::root_key(&release, name)?]) };
    let mut g = graph::Graph::new();
    g.insert("bstr".into(), storage(&tmp.path().join("bstr"), selected("bstr@1.13.1")?)?);
    for (name, deps) in
        [(WRITE, &["bstr"][..]), (REQUEST, &["bstr", WRITE]), (DEF, &["bstr", REQUEST]), (QUOTE, &["bstr"])]
    {
        let original = selected(name)?;
        let mut p = package(tmp.path(), name, original, deps)?;
        if name == DEF {
            ensure!(original.deps == p.deps, "changed PE definition inputs");
            p.src = original.src.clone();
        } else {
            let requests = ["ExportRequest", "ExportNumbering", "AssignedExport", "Destination"];
            let body = match name {
                WRITE => select(
                    &original.src,
                    &["ExportSymbol", "ExportTarget", "ExportRenames"],
                    &["ExportSymbol", "ExportTarget"],
                    false,
                )?,
                REQUEST => select(&original.src, &requests, &requests, true)?,
                QUOTE => select(&original.src, &[], &[], false)?,
                _ => unreachable!(),
            };
            fs::write(p.src.join("lib.rs"), body)?;
        }
        g.insert(name.into(), p);
    }
    // A normal comparison driver has one public root. Only re-export the
    // exact four imports, and run the same fixture against this graph.
    let mut source = standalone::fixture("policy_names")?;
    let mut derives = standalone::fixture("policy_records")?;
    let root_id = "byte_names";
    let imports = [WRITE, REQUEST, DEF, QUOTE];
    let api = package(tmp.path(), root_id, selected(DEF)?, &imports)?;
    let mut exports = String::new();
    for name in imports {
        let prefix = format!("use {}::", graph::ident(name));
        ensure!(source.matches(&prefix).count() == 1, "changed policy imports");
        let line = source.lines().find(|s| s.starts_with(&prefix)).context("missing import")?;
        exports.push_str(&format!("pub {line}\n"));
        if name == WRITE || name == REQUEST {
            ensure!(derives.matches(line).count() == 1, "unexpected record imports");
            derives = derives.replace(&prefix, "use byte_names::");
        }
        source = source.replace(&prefix, "use byte_names::");
    }
    fs::write(api.src.join("lib.rs"), exports)?;
    g.insert(root_id.into(), api);
    let order = graph::order(&g);
    ensure!(order.len() == g.len() && order.last().is_some_and(|s| s == root_id), "missing policy units");
    let (root, _) = crate::staging::workspace()?;
    let r = Resolver::for_translation(&g, &order)?;
    let mut labels = BTreeMap::new();
    for key in &order {
        let (label, _) = crate::emit::generate(&root, key, &g[key], &labels, &r)?;
        if key == REQUEST {
            let stage = root.join(label.trim_start_matches("//"));
            let trace: Value = serde_json::from_slice(&fs::read(stage.join("byte_strings.json"))?)?;
            ensure!(
                trace["files"][0]["byte_records"].as_array().is_some_and(|l| l.len() == 2),
                "missing export footprints"
            );
            ensure!(
                fs::read_to_string(stage.join("src/lib.rs"))?.matches("::core::mem::offset_of!(").count() == 18,
                "missing export offset assertions"
            );
        }
        eprintln!("selected policy library {key} {label}");
        labels.insert(key.clone(), label);
    }
    let units = order.iter().map(|k| (graph::ident(k), &g[k], labels[k].as_str())).collect::<Vec<_>>();
    // Independently captured with the complete locked release libraries.
    for (name, code, rows, digest) in [
        ("policy_names", source, 2112, "02899322888bd3583e47a8552e3dc4ddaea97f29597e27ad684a600718173a30"),
        ("policy_records", derives, 1024, "8e3b4446acafba46d118b04c8fa28c742df6bf1bf64e10ce486579ed420ba833"),
    ] {
        let scratch = tempfile::tempdir()?;
        let driver = scratch.path().join("driver.rs");
        fs::write(&driver, code)?;
        let report = standalone::compare_units((&root, &r), &units, scratch.path(), &driver, rows)?;
        ensure!(
            report["runs"]["rattle"][0]["stdout"]["sha256"] == digest,
            "{name} differs from complete selected Rust"
        );
    }
    Ok(())
}
