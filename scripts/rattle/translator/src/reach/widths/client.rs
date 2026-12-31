//! Preserve the application capture. If an independent comparison client
//! needs another concrete predecessor, check it against the original Rust
//! graph, rebuild the witnesses from scratch, and publish separate packages.
use super::*;
use crate::{
    emit,
    reports::{digest, digest_bytes},
};

type Labels = BTreeMap<String, String>;

/// Keep the exact Rust inputs to the width checks alive through method
/// replay. The original Cargo graph still supplies the reference binary.
#[derive(Debug)]
pub(in crate::reach) struct Specialization {
    pub(in crate::reach) graph: Graph,
    pub(in crate::reach) evidence: Value,
    _sources: tempfile::TempDir,
}

struct Variant {
    path: PathBuf,
    old: String,
    new: String,
    evidence: Value,
}

fn variant(
    graph: &Graph,
    order: &[String],
    name: &str,
    record: &Value,
    usage: &Index,
    dir: &Path,
) -> Result<(Package, Variant)> {
    let p = &graph[name];
    let id = ident(name);
    let key = record["parameter"].as_str().context("missing predecessor key")?;
    ensure!(record["validated"] == true && record["provider"] == id, "unchecked predecessor");
    let mut index = local(&Resolver::new(graph)?, p, &id, false)?;
    let mut entries = index.previous.iter().filter(|(g, _)| g.function.key == key);
    let (guard, sites) = entries.next().context("predecessor absent from original library")?;
    ensure!(entries.next().is_none(), "ambiguous predecessor");
    let mut selected: BTreeSet<usize> = serde_json::from_value(record["selected_widths"].clone())?;
    let test: BTreeSet<usize> = serde_json::from_value(record["additional_test_widths"].clone())?;
    let original = selected.union(&test).copied().collect::<BTreeSet<_>>();
    let copy = crate::resources::snapshot(p, &dir.join("base"))?;
    let base = predecessor::write(p, &copy, guard, sites, &selected, original.clone())?;
    let mut expected = record.clone();
    let fields = expected.as_object_mut().context("invalid predecessor record")?;
    fields.remove("validated");
    fields.remove("tracked_references");
    ensure!(base.patch.report == expected, "predecessor projection no longer reproduces");
    let old = fs::read_to_string(&base.patch.file)?;
    let path = base.patch.file.strip_prefix(&copy.src)?.to_owned();
    let needed = usage.instances.get(key).cloned().unwrap_or_default();
    ensure!(!needed.contains(&0), "a zero-width client would overflow the checked predecessor");
    let added = needed.difference(&original).copied().collect::<BTreeSet<_>>();
    selected.extend(&added);
    index.instances.insert(key.to_owned(), selected);
    let (unit, copy, updated) = predecessor::propose(graph, order, &index, guard, sites, &dir.join("extended"))?;
    ensure!(
        unit == name
            && updated.patch.file == copy.src.join(&path)
            && updated.patch.report["additional_test_widths"] == record["additional_test_widths"],
        "client changed predecessor definition or test widths"
    );
    let new = fs::read_to_string(&updated.patch.file)?;
    ensure!(added.is_empty() == (old == new), "unexplained predecessor change");
    let evidence = json!({"parameter":key,"source":path,"used":needed,"added":added,
        "before":digest_bytes(old.as_bytes()),"after":digest_bytes(new.as_bytes())});
    Ok((copy, Variant { path, old, new, evidence }))
}

fn package(root: &Path, label: &str, id: &str) -> Result<PathBuf> {
    let hash = label
        .strip_prefix("//bald_translated/")
        .and_then(|s| s.strip_suffix(&format!("/{id}")))
        .context("unexpected source label")?;
    ensure!(hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()), "unexpected package digest");
    let folder = root.join(label.trim_start_matches("//"));
    ensure!(!folder.is_symlink() && emit::hash(&folder)? == hash, "modified package for {id}");
    Ok(folder)
}

fn copy_package(from: &Path, to: &Path) -> Result<()> {
    for item in fs::read_dir(from)? {
        let item = item?;
        let dst = to.join(item.file_name());
        let name = item.file_name().into_string().map_err(|_| anyhow::anyhow!("invalid package file"))?;
        let kind = item.file_type()?;
        match name.as_str() {
            "src" | "rust-reference" if kind.is_dir() => emit::copy(&item.path(), &dst)?,
            "BUILD.bazel" | "dispatch.json" if kind.is_file() => {
                fs::copy(item.path(), dst)?;
            }
            _ => bail!("unsupported metadata in a width-dependent package: {name}"),
        }
    }
    ensure!(emit::hash(from)? == emit::hash(to)?, "incomplete private package");
    Ok(())
}

fn publish(
    root: &Path,
    graph: &Graph,
    order: &[String],
    old: &Labels,
    edits: &BTreeMap<String, Variant>,
) -> Result<Labels> {
    let mut labels = old.clone();
    for name in order {
        let id = ident(name);
        let variant = edits.get(name).filter(|e| e.old != e.new);
        let deps = graph[name].deps.iter().filter(|d| labels[*d] != old[*d]).collect::<Vec<_>>();
        if variant.is_none() && deps.is_empty() {
            continue;
        }
        let original = package(root, &old[name], &id)?;
        let stage = tempfile::tempdir_in(root)?;
        let dest = stage.path();
        copy_package(&original, dest)?;
        if let Some(edit) = variant {
            for folder in ["src", "rust-reference/src"] {
                let base = dest.join(folder);
                if folder != "src" && !base.try_exists()? {
                    continue;
                }
                let file = base.join(&edit.path);
                ensure!(fs::read_to_string(&file)? == edit.old, "width source was also transformed in {name}");
                fs::write(file, &edit.new)?;
            }
        }
        let file = dest.join("BUILD.bazel");
        let mut build = fs::read_to_string(&file)?;
        for dep in deps {
            let from = format!("\"{}\"", old[dep]);
            let to = format!("\"{}\"", labels[dep]);
            ensure!(
                build.matches(&from).count() == 1
                    && build.lines().any(|l| l.starts_with("    deps = ") && l.contains(&from)),
                "unrecognized dependency edge {name} -> {dep}"
            );
            build = build.replace(&from, &to);
        }
        fs::write(file, build)?;
        ensure!(package(root, &old[name], &id)? == original, "original label changed");
        labels.insert(name.clone(), emit::publish(root, &id, stage)?);
    }
    Ok(labels)
}

pub(in crate::reach) fn specialize(
    root: &Path,
    graph: &Graph,
    order: &[String],
    application: &Value,
    labels: &mut Labels,
    driver: &Path,
) -> Result<Option<Specialization>> {
    let providers =
        order.iter().filter(|n| application["widths"][*n]["rule"] == "checked const predecessor").collect::<Vec<_>>();
    if providers.is_empty() {
        return Ok(None);
    }
    ensure!(order.len() == labels.len() && order.iter().all(|n| labels.contains_key(n)), "incomplete comparison graph");
    let sha = digest(driver)?;
    let (rows, mir) = Resolver::new(graph)?.width_client(order, driver)?;
    let mut usage = Index::default();
    usage.extend(&rows)?;
    let temp = tempfile::tempdir()?;
    let mut extended = graph.clone();
    let mut changes = BTreeMap::new();
    let mut records = json!({});
    for name in providers {
        let dir = temp.path().join(ident(name));
        fs::create_dir(&dir)?;
        let (copy, edit) = variant(graph, order, name, &application["widths"][name], &usage, &dir)?;
        extended.insert(name.clone(), copy);
        records[name] = edit.evidence.clone();
        changes.insert(name.clone(), edit);
    }
    let (now, checked) = Resolver::new(&extended)?.width_client(order, driver)?;
    ensure!(rows == now && digest(driver)? == sha, "client or observed widths changed after projection");
    let renumbered = crate::mir_labels::compare(&mir, &checked).context("predecessor projection changed client MIR")?;
    let projected = publish(root, graph, order, labels, &changes)?;
    let evidence = json!({"scope":"client only","driver_sha256":sha,"observations_sha256":digest_bytes(rows.as_bytes()),
        "rust_mir_sha256":digest_bytes(mir.as_bytes()),"renumbered_allocations":renumbered,
        "captured_labels":labels,"labels":projected,"providers":records});
    *labels = projected;
    Ok(Some(Specialization { graph: extended, evidence, _sources: temp }))
}
