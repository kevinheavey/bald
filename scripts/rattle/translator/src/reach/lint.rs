//! A registry dependency can build under Cargo but fail a direct lint
//! check on a raw slice autoref. Check both snapshots with the existing
//! compiler-validated rewrite. Neither snapshot used by Cargo is edited.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::Path};

fn checked_copy(resolver: &Resolver<'_>, id: &str, p: &Package) -> Result<Value> {
    let errors = resolver.library_errors(id, p, &p.src, false)?;
    let mut reads = BTreeSet::new();
    for diagnostic in errors {
        ensure!(diagnostic["code"]["code"] == "dangerous_implicit_autorefs", "unrelated library failure");
        let mut primary =
            diagnostic["spans"].as_array().context("missing lint spans")?.iter().filter(|s| s["is_primary"] == true);
        let at = primary.next().context("missing primary autoref span")?;
        ensure!(primary.next().is_none() && at["expansion"].is_null(), "indirect autoref diagnostic");
        let file = Path::new(at["file_name"].as_str().context("missing autoref source")?).strip_prefix(&p.src)?;
        let start = at["byte_start"].as_u64().context("autoref start")?;
        let end = at["byte_end"].as_u64().context("autoref end")?;
        ensure!(end > start && reads.insert((file.to_owned(), start, end)), "ambiguous autoref");
    }
    ensure!(!reads.is_empty(), "no inherited raw slice borrows");

    let tmp = tempfile::tempdir()?;
    let copy = crate::resources::snapshot(p, &tmp.path().join("trial"))?;
    let records = resolver.discover(id, p, &copy.src)?;
    // This includes ordinary lint checks and typed target checks in
    // library AND test modes. No cap or lint attribute is needed here.
    let report = crate::slice_params::apply(&copy.src, id, p, resolver, &records)?;
    crate::resources::verify(&copy)?;
    let sites = report["sites"].as_array().context("missing raw slice uses")?;
    for (path, start, end) in &reads {
        ensure!(
            sites.iter().any(|s| s["operation"] == "len"
                && s["file"] == json!(path)
                && s["byte"] == *start
                && s["before"].as_str().is_some_and(|text| text.len() as u64 == end - start)),
            "implicit reference outside the checked raw slice reads"
        );
    }
    Ok(json!({
        "denied_autorefs":reads, "rule":report["rule"], "helper_sha256":report["helper_sha256"],
        "sites":sites, "checked":["library","tests"]
    }))
}

pub(super) fn same_borrows(resolver: &Resolver<'_>, id: &str, p: &Package, projected: &Package) -> Result<Value> {
    ensure!(p.registry_dependency() && !p.test, "expected an upstream Cargo library");
    let before = checked_copy(resolver, id, p)?;
    let after = checked_copy(resolver, id, projected)?;
    ensure!(before == after, "raw slice adaptation changed during projection");
    Ok(before)
}

// An inactive collection module can itself contain the original denied
// autoref. Verify that the diagnostic disappears only inside an omitted
// range. Recheck both snapshots, including their unit tests.
pub(super) fn owner_snapshot(
    resolver: &Resolver<'_>,
    id: &str,
    p: &Package,
    projected: &Package,
    cuts: &[super::Cut],
) -> Result<()> {
    if let Err(primary) = resolver.check_lints(id, p, &p.src, false) {
        if !p.registry_dependency() {
            return Err(primary);
        }
        let before = checked_copy(resolver, id, p)?;
        if resolver.check_lints(id, p, &projected.src, false).is_ok() {
            for item in before["denied_autorefs"].as_array().context("missing autoref inventory")? {
                let path = p.src.join(item[0].as_str().context("missing autoref path")?);
                let lo = item[1].as_u64().context("missing first byte")? as usize;
                let hi = item[2].as_u64().context("missing last byte")? as usize;
                ensure!(
                    cuts.iter().any(|c| c.path == path && c.range.start <= lo && c.range.end >= hi),
                    "autoref changed outside the removed API"
                );
            }
        } else {
            // local_check already compared both adapted copies.
            return Ok(());
        }
    } else {
        resolver.check_lints(id, p, &p.src, true)?;
    }
    resolver.check_lints(id, p, &projected.src, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        graph::Graph,
        reach::{Cut, DEBUG, local_check},
    };
    use std::fs;
    use syn::visit::Visit;

    #[test]
    #[ignore = "requires the locked Cargo graph and rustc-dev"]
    fn locked_projection_rechecks_the_allocator_library() -> Result<()> {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
        let graph = crate::graph::load(repo, &["hashbrown@0.15.5".into()], false, &["--release".into()])?;
        let name = crate::graph::root_key(&graph, "allocator-api2@0.2.21")?;
        let package = &graph[&name];
        let resolver = Resolver::new(&graph)?;
        // Replay only the four syntax candidates in these modules.
        // The application survey independently decides reachability.
        let mut cuts = vec![];
        for file in ["stable/vec/mod.rs", "stable/vec/drain.rs", "stable/vec/into_iter.rs"] {
            let path = package.src.join(file);
            let mut collector = crate::reach::Candidates::default();
            collector.visit_file(&syn::parse_file(&fs::read_to_string(&path)?)?);
            for (range, reason) in collector.0 {
                if reason == "unsized trait argument" {
                    cuts.push(Cut { path: path.clone(), range, reason, owners: vec![] });
                }
            }
        }
        assert_eq!(cuts.len(), 4);
        let tmp = tempfile::tempdir()?;
        let (_, proof) = local_check(&graph, &resolver, &name, &cuts, tmp.path())?;
        let proof = proof.context("missing release lint evidence")?;
        assert_eq!(proof["denied_autorefs"].as_array().unwrap().len(), 1);
        assert_eq!(proof["checked"], json!(["library", "tests"]));
        Ok(())
    }

    fn run(extra: &str, deletion: &str, registry: bool) -> Result<Option<Value>> {
        let original = include_str!("../../fixtures/slice_params/lib.rs").replace("(&*input)", "(*input)");
        let text = format!("{original}\n{extra}");
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("original");
        fs::create_dir(&src)?;
        let path = src.join("lib.rs");
        fs::write(&path, &text)?;
        let p = Package {
            edition: "2024".into(),
            src,
            external: registry,
            package_id: "registry+https://example.invalid#views@1.0".into(),
            profile: json!({"debug_assertions":false,"overflow_checks":false}),
            ..Default::default()
        };
        let graph = Graph::from([("views".into(), p)]);
        let resolver = Resolver::new(&graph)?;
        let start = text.rfind(deletion).context("missing candidate")?;
        let cut = Cut { path: path.clone(), range: start..start + deletion.len(), owners: vec![], reason: DEBUG };
        let (result, proof) = local_check(&graph, &resolver, "views", &[cut], tmp.path())?;
        assert_eq!(fs::read_to_string(path)?, text);
        let projected = fs::read_to_string(result.src.join("lib.rs"))?;
        assert_eq!(projected, text.replace(deletion, &" ".repeat(deletion.len())));
        assert!(!projected.contains("__read_len"));
        Ok(proof)
    }

    #[test]
    fn both_sides_recheck_the_same_raw_slice_uses() -> Result<()> {
        let extra = "#[derive(Debug)]\npub struct Sample;\n";
        let remove = "#[derive(Debug)]";
        let proof = run(extra, remove, true)?.context("missing evidence")?;
        assert_eq!(proof["denied_autorefs"].as_array().unwrap().len(), 2);
        assert_eq!(proof["sites"].as_array().unwrap().len(), 8);
        for bad in [
            format!("#[deny(missing_debug_implementations)]\n{extra}"),
            format!("{extra}#[cfg(test)] fn debug(x:Sample) {{ let _ = format!(\"{{x:?}}\"); }}"),
            format!("{extra}pub unsafe fn hidden(a:*const [u8])->usize {{unsafe{{(*a).len()}}}}"),
        ] {
            let reason = run(&bad, remove, true).unwrap_err().to_string();
            assert!(reason.contains("error"), "{reason}");
        }
        assert!(run(extra, remove, false).unwrap_err().to_string().contains("implicit autoref"));
        Ok(())
    }
}
