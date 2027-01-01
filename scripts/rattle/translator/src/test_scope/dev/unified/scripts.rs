//! A target library and a host build dependency may legitimately use
//! the same package. Cargo's build-script-executed message has no unit
//! index. Match both the captured graph and the private output root.
use super::*;

// Enabling a feature can put the compiled target script after the
// host's in Cargo's unit table. Only permute complete, distinct script
// compiler units of the same package. Their run units must still use
// the identical inputs, including every field of the edge.
pub(super) fn equivalent(expected: &Value, actual: &Value) -> Result<bool> {
    if expected == actual {
        return Ok(true);
    }
    let reference = array(&expected["units"])?;
    let observed = array(&actual["units"])?;
    if reference.len() != observed.len() {
        return Ok(false);
    }
    let is_script =
        |u: &Value| u["mode"] == "build" && u["platform"].is_null() && u["target"]["kind"] == json!(["custom-build"]);
    let mut map = BTreeMap::new();
    for (i, (want, got)) in reference.iter().zip(observed).enumerate() {
        if want == got || !is_script(got) {
            continue;
        }
        if !is_script(want) || want["pkg_id"] != got["pkg_id"] {
            return Ok(false);
        }
        let mut matching = reference.iter().enumerate().filter(|(_, u)| *u == got);
        let Some((j, _)) = matching.next() else { return Ok(false) };
        if matching.next().is_some() {
            return Ok(false);
        }
        map.insert(i, j);
    }
    if map.is_empty() || map.keys().copied().collect::<BTreeSet<_>>() != map.values().copied().collect() {
        return Ok(false);
    }
    for root in array(&actual["roots"])? {
        let i = usize::try_from(root.as_u64().context("invalid graph root")?)?;
        if map.contains_key(&i) {
            return Ok(false);
        }
    }
    let mut changed = actual.clone();
    let units = changed["units"].as_array_mut().context("missing supplemental units")?;
    for (&i, &j) in &map {
        units[j] = observed[i].clone();
    }
    for u in units {
        let run_id = (u["mode"] == "run-custom-build").then(|| u["pkg_id"].clone());
        for e in u["dependencies"].as_array_mut().context("missing unit edges")? {
            let i = usize::try_from(e["index"].as_u64().context("invalid dependency index")?)?;
            if let Some(&j) = map.get(&i) {
                if run_id.as_ref() != Some(&reference[j]["pkg_id"]) {
                    return Ok(false);
                }
                e["index"] = json!(j);
            }
        }
    }
    Ok(*expected == changed)
}

pub(super) fn select(graph: &Value, library: &Value, output: &Path, bytes: &[u8]) -> Result<(Value, usize)> {
    let id = &library["pkg_id"];
    let mut host = 0;
    let mut target = 0;
    for u in array(&graph["units"])? {
        if u["pkg_id"] != *id || u["mode"] != "run-custom-build" {
            continue;
        }
        ensure!(u["target"]["kind"] == json!(["custom-build"]), "invalid shared script unit");
        if u["platform"].is_null() {
            host += 1;
        } else {
            ensure!(
                u["platform"] == TARGET && u["features"] == library["features"],
                "different shared script target or features"
            );
            target += 1;
        }
    }
    ensure!(target == 1, "expected one target script in the shared graph");
    let root = output.canonicalize()?;
    let mut seen = BTreeSet::new();
    let mut found = None;
    for line in std::str::from_utf8(bytes)?.lines() {
        let e: Value = serde_json::from_str(line)?;
        if e["reason"] != "build-script-executed" || e["package_id"] != *id {
            continue;
        }
        let dir = Path::new(text(&e["out_dir"])?);
        let actual = dir.canonicalize()?;
        ensure!(dir.is_dir() && seen.insert(actual.clone()), "missing or repeated shared script directory");
        let rel = actual.strip_prefix(&root).context("shared script outside the private check")?;
        let target_path = rel.strip_prefix(TARGET).ok();
        let suffix = target_path.unwrap_or(rel);
        // Pinned Cargo uses [triple/]profile/build/package/hash/out.
        // Reject a different triple even if the graph has a host unit.
        let parts = suffix.iter().collect::<Vec<_>>();
        let [profile, build, _, _, out] = parts.as_slice() else { anyhow::bail!("unexpected shared script path") };
        ensure!(
            (*profile == "release" || *profile == "debug") && *build == "build" && *out == "out",
            "unexpected shared script layout"
        );
        if target_path.is_some() {
            ensure!(found.replace(e).is_none(), "multiple shared target scripts");
        }
    }
    let checked = found.context("missing supplemental target build script")?;
    ensure!(seen.len() == host + 1, "host build scripts disagree with the shared graph");
    Ok((checked, host))
}
