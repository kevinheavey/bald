//! Compare a client of a specific application projection. It cannot
//! become a dependency of an ordinary package generation.
use super::*;
use crate::{compare, emit, reports, resolve, script, staging};

#[cfg(test)]
mod json_tests;
#[cfg(test)]
mod parallel;
#[cfg(test)]
mod release_tests;
mod subset;

fn json_file(dir: &Path, name: &str) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(dir.join(name))?)?)
}

#[derive(PartialEq)]
struct Capture {
    report: Value,
    probes: Value,
    survey: Option<Value>,
    manifest: Value,
}

// Older observers could miss size/align queries in generic callees.
// Replaying only the recorded rows cannot identify a missing instance.
fn check_cell_observer(manifest: &Value, report: &Value) -> Result<()> {
    ensure!(
        report["cell_layouts"].is_null()
            || manifest["tools"]["reach_adapter_sha256"] == reports::digest_bytes(resolve::CAPTURE),
        "recapture union layouts with the current reach adapter"
    );
    Ok(())
}

fn check(run: &Path) -> Result<Capture> {
    let manifest = json_file(run, "invocation.json")?;
    let failed = manifest["status"] == "failed";
    ensure!(
        (manifest["status"] == "succeeded" || failed)
            && manifest["args"][0] == "reach"
            && manifest["id"].as_str() == run.file_name().and_then(|s| s.to_str()),
        "expected a completed reach run"
    );
    let read = |name: &str| -> Result<Value> {
        let bytes = fs::read(run.join(name))?;
        ensure!(manifest["sha256"][name] == reports::digest_bytes(&bytes), "changed reach result: {name}");
        Ok(serde_json::from_slice(&bytes)?)
    };
    let report = read("report.json")?;
    ensure!(report["validated"] == true && report["target"] == graph::TARGET, "missing application validation");
    check_cell_observer(&manifest, &report)?;
    let probes = read("probes.json")?;
    let summary = read("summary.json")?;
    let survey = if failed {
        let plan = read("plan.json")?;
        subset::validate(&manifest, &report, &probes, &summary, &plan)?;
        Some(plan)
    } else {
        None
    };
    Ok(Capture { report, probes, survey, manifest })
}

pub(crate) fn compare(run: &Path, driver: &Path, mut options: compare::Options, output: &Path) -> Result<()> {
    let run = run.canonicalize()?;
    let capture = check(&run)?;
    let Capture { report, probes, survey, .. } = &capture;
    let app = report["application"].as_str().context("missing application")?;
    let flags: Vec<String> = serde_json::from_value(report["flags"].clone())?;
    ensure!(
        flags.ends_with(&["--bin".into(), app.into()])
            && flags[..flags.len() - 2]
                .iter()
                .all(|s| matches!(s.as_str(), "--release" | "--all-features" | "--no-default-features")
                    || s.starts_with("--features=")),
        "unexpected captured Cargo arguments"
    );
    let mut labels: BTreeMap<String, String> = serde_json::from_value(report["labels"].clone())?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = [app.to_string()];
    let mut graph = graph::reach(repo, &roots, &flags)?.0;
    if let Some(plan) = survey {
        let client = fs::read(driver)?;
        let subset = subset::select(&graph, plan, probes, &mut labels, &client)?;
        eprintln!("Application survey failed. Comparing only the MIR-checked dependencies of {}.", subset["roots"]);
        options.application_subset = Some(subset);
    }
    let selected = graph::closure(&graph, &labels.keys().cloned().collect::<Vec<_>>())?;
    ensure!(!labels.is_empty() && selected.iter().eq(labels.keys()), "missing transitive application dependency");
    let mut test_labels = BTreeMap::new();
    if let (Some(plan), Some(selection)) = (survey, &mut options.application_subset) {
        test_labels = subset::test_labels(&graph, plan, probes, &report["labels"], &selected)?;
        if !test_labels.is_empty() {
            selection["replayed_test_dependencies"] = json!(test_labels);
        }
    }
    let (root, tools) = staging::workspace()?;
    for (name, label) in labels.iter().chain(&test_labels) {
        let pkg = &graph[name];
        let id = ident(name);
        let expected = &report["expected_units"][&id];
        verify_source(expected, &pkg.src)?;
        ensure!(
            report["widths"][name].is_null() || report["widths"][name]["validated"] == true,
            "unvalidated application widths for {name}"
        );
        ensure!(
            expected["profile"] == pkg.profile
                && pkg.aliases_match(expected)
                && expected["features"] == json!(pkg.features)
                && expected["package_id"] == pkg.package_id
                && probes[name]["stage"] == "passed MIR",
            "changed or unchecked dependency {name}"
        );
        let result = &report["libraries"][name];
        ensure!(
            result["layout"].is_null() || result["layout_validated"] == true,
            "unchecked application layout for {name}"
        );
        let digest = label
            .strip_prefix("//bald_translated/")
            .and_then(|s| s.strip_suffix(&format!("/{id}")))
            .context("invalid package label")?;
        ensure!(digest.len() == 64 && digest.bytes().all(|c| c.is_ascii_hexdigit()), "invalid package digest");
        let dir = root.join(label.trim_start_matches("//"));
        ensure!(emit::hash(&dir)? == digest && !dir.is_symlink(), "modified generated dependency {name}");
        graph.get_mut(name).unwrap().cell_layouts = crate::cell_union::replay(&dir, &report["cell_layouts"][name])?;
    }
    graph.retain(|name, _| selected.contains(name) || test_labels.contains_key(name));
    script::collect(repo, &mut graph, &roots, false, &flags)?;
    let verify_inputs = || -> Result<()> {
        for (name, package) in &graph {
            let expected = &report["expected_units"][ident(name)];
            verify_source(expected, &package.src)?;
            ensure!(
                script::build_inputs(package)? == expected["build_inputs"],
                "changed or unrecorded Cargo inputs for {name}"
            );
        }
        Ok(())
    };
    verify_inputs()?;
    let order = graph::order(&graph).into_iter().filter(|name| selected.contains(name)).collect::<Vec<_>>();
    ensure!(order.len() == labels.len(), "unresolved Cargo dependency in application comparison");
    let variant = widths::client::specialize(&root, &graph, &order, report, &mut labels, driver)?;
    if let Some(projected) = &variant {
        crate::probe::run(&root, &tools, &graph, &order, &labels, output)?;
        options.client_widths = Some(projected.evidence.clone());
        verify_inputs()?;
    }
    // Only replay sees the projected widths and supplemental test labels.
    // The Rust executable must still use the original release libraries.
    let units = order.iter().map(|n| (ident(n), &graph[n], labels[n].as_str())).collect::<Vec<_>>();
    options.application = Some(run.clone());
    let replay = variant.as_ref().map_or(&graph, |v| &v.graph);
    let mut replay_labels = labels.clone();
    replay_labels.extend(test_labels);
    let resolver = resolve::Resolver::new(replay)?;
    replay_libraries(&root, replay, &order, report, &replay_labels, &resolver)?;
    compare::run_units(&root, &units, driver, options, output, &resolver)?;
    verify_inputs()?;
    ensure!(capture == check(&run)?, "changed application evidence during comparison");
    Ok(())
}

// Some providers are regenerated from Rust when replaying their
// metadata. Reconstruct the recorded projection for that step only.
// Full Rust libraries are still used for compiling the reference client.
fn replay_cuts(name: &str, p: &graph::Package, record: &Value) -> Result<Vec<Cut>> {
    if record["decision"] != "application subset" {
        return Ok(vec![]);
    }
    let candidates = record["candidates"].as_array().context("missing captured removals")?;
    let reason = if candidates.iter().any(|c| c["reason"] == prefetch::REASON) {
        ensure!(
            !p.external && candidates.iter().all(|c| c["reason"] == prefetch::REASON && c["source"] == "lib.rs"),
            "invalid prefetch projection"
        );
        prefetch::REASON
    } else if candidates.iter().any(|c| c["reason"] == MUTATE_ENV) {
        ensure!(!p.external && candidates.iter().all(|c| c["reason"] == MUTATE_ENV), "invalid environment projection");
        MUTATE_ENV
    } else if !candidates.is_empty() && candidates.iter().all(|c| c["reason"] == DEBUG) {
        ensure!(p.external, "invalid Debug projection");
        DEBUG
    } else {
        // Other kinds of cuts can occur together. Never reconstruct part
        // of a projection. If a provider needs them to reproduce its label,
        // the normal generation and exact digest check in replay will fail.
        return Ok(vec![]);
    };
    ensure!(record["original_sha256"] == emit::hash(&p.src)?, "changed projection input for {name}");
    let mut cuts = vec![];
    let mut seen = BTreeSet::new();
    let mut parsed = BTreeMap::<PathBuf, Candidates>::new();
    let mut hints = vec![];
    let mut hashes = BTreeSet::new();
    let id = ident(name);
    for candidate in candidates {
        let file = Path::new(candidate["source"].as_str().context("missing projection input")?);
        ensure!(file.components().all(|c| matches!(c, std::path::Component::Normal(_))), "invalid projection input");
        let path = p.src.join(file);
        ensure!(path.is_file() && path.canonicalize()?.starts_with(p.src.canonicalize()?), "bad projection path");
        let start: usize = serde_json::from_value(candidate["start"].clone())?;
        let end: usize = serde_json::from_value(candidate["end"].clone())?;
        let range = start..end;
        if !parsed.contains_key(&path) {
            let text = fs::read_to_string(&path)?;
            ensure!(!text.starts_with('\u{feff}'), "unexpected byte order mark");
            let mut items = Candidates::default();
            let file = syn::parse_file(&text)?;
            if reason == prefetch::REASON {
                hints = prefetch::sites(&file);
                items.0.extend(hints.iter().map(|(range, _)| (range.clone(), reason)));
            } else {
                items.visit_file(&file);
            }
            parsed.insert(path.clone(), items);
        }
        ensure!(
            parsed[&path].0.contains(&(range.clone(), reason)) && seen.insert((path.clone(), start)),
            "invalid captured {reason} span for {name}"
        );
        let owners: Vec<String> = serde_json::from_value(candidate["owners"].clone())?;
        if reason == prefetch::REASON {
            ensure!(
                hints.iter().any(|(span, item)| span == &range && prefetch::valid_owners(item, &owners)),
                "invalid prefetch owners"
            );
        } else {
            ensure!(
                owners.len() == 1 && (reason != DEBUG || debug_owner(&owners)),
                "invalid {reason} owner for {name}"
            );
        }
        for owner in &owners {
            ensure!(
                owner.split_once(':').is_some_and(|(krate, _)| krate == id)
                    && hashes.insert(definition(owner)?.to_owned()),
                "invalid {reason} owner for {name}"
            );
        }
        cuts.push(Cut { path, range, owners, reason });
    }
    Ok(cuts)
}

pub(super) fn replay_libraries(
    root: &Path,
    graph: &Graph,
    order: &[String],
    report: &Value,
    labels: &BTreeMap<String, String>,
    resolver: &resolve::Resolver<'_>,
) -> Result<()> {
    let copies = tempfile::tempdir()?;
    let mut hints = Graph::new();
    for name in order {
        let cuts = replay_cuts(name, &graph[name], &report["libraries"][name])?;
        let projected;
        let input = if cuts.is_empty() {
            &graph[name]
        } else {
            (projected, _) = local_check(graph, resolver, name, &cuts, copies.path())?;
            if cuts[0].reason == prefetch::REASON {
                hints.insert(name.clone(), projected.clone());
            }
            &projected
        };
        crate::boolean::replay(root, name, input, &labels[name], labels, resolver)?;
    }
    prefetch::check_together(graph, resolver, &hints)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn prefetch_replay_requires_the_original_inline_item_and_constant() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("src");
        fs::create_dir(&src)?;
        let input =
            "#[inline(always)] fn prefetch_t0(p: *const i8) { unsafe { core::arch::x86_64::_mm_prefetch(p, 3) }; }";
        fs::write(src.join("lib.rs"), input)?;
        let p = graph::Package { src, edition: "2024".into(), ..Default::default() };
        let function = "worker:DefPathHash(1):prefetch_t0";
        let hint = "worker:DefPathHash(2):prefetch_t0::{constant#0}";
        let cut = json!({"source":"lib.rs","start":0,"end":input.len(),"reason":prefetch::REASON,
                         "owners":[function,hint]});
        let valid = json!({"decision":"application subset","original_sha256":emit::hash(&p.src)?,"candidates":[cut]});
        let actual = replay_cuts("worker", &p, &valid)?;
        assert_eq!(actual[0].owners, [function, hint]);
        for (field, value) in [
            ("start", json!(1)),
            ("source", json!("../src/lib.rs")),
            ("owners", json!([hint, function])),
            ("owners", json!([function, "worker:DefPathHash(2):other::{constant#0}"])),
            ("owners", json!([function, "elsewhere:DefPathHash(2):prefetch_t0::{constant#0}"])),
        ] {
            let mut changed = valid.clone();
            changed["candidates"][0][field] = value;
            assert!(replay_cuts("worker", &p, &changed).is_err(), "{field}");
        }
        Ok(())
    }

    #[test]
    fn replay_uses_only_recorded_functions_inside_the_original_source() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("src");
        fs::create_dir(&src)?;
        let input = "pub unsafe fn clear(k:&str){unsafe{std::env::remove_var(k)};}";
        let file = src.join("lib.rs");
        fs::write(&file, input)?;
        let p = graph::Package { src, edition: "2024".into(), ..Default::default() };
        let cut = json!({"source":"lib.rs","start":0,"end":input.len(),"reason":MUTATE_ENV,
                         "owners":["sample:DefPathHash(1):clear"]});
        let valid = json!({"decision":"application subset","original_sha256":emit::hash(&p.src)?,"candidates":[cut]});
        let actual = replay_cuts("sample", &p, &valid)?;
        assert_eq!(actual.len(), 1);
        assert_eq!(actual[0].range, 0..input.len());
        assert_eq!(actual[0].path, file);
        for (field, value) in [
            ("source", json!("../src/lib.rs")),
            ("end", json!(input.len() + 1)),
            ("start", json!(1)),
            ("owners", json!(["not a definition"])),
        ] {
            let mut altered = valid.clone();
            altered["candidates"][0][field] = value;
            assert!(replay_cuts("sample", &p, &altered).is_err(), "{field}");
        }
        let mut duplicate = valid.clone();
        duplicate["candidates"].as_array_mut().unwrap().push(cut);
        assert!(replay_cuts("sample", &p, &duplicate).is_err());
        fs::write(file, format!("{input}\npub fn unrelated(){{}}"))?;
        assert!(replay_cuts("sample", &p, &valid).is_err());
        Ok(())
    }

    #[test]
    fn debug_replay_requires_exact_standalone_derives_and_owners() -> Result<()> {
        let d = tempfile::tempdir()?;
        let src = d.path().join("src");
        fs::create_dir(&src)?;
        let standalone = "#[derive(Debug)]";
        let joined = "#[derive(Clone,Debug)]";
        let code =
            format!("// α\r\n{standalone}\r\npub struct A;\n{joined}\npub struct B;\n{standalone}\npub struct C;");
        fs::write(src.join("lib.rs"), &code)?;
        let p = graph::Package { src, external: true, edition: "2024".into(), ..Default::default() };
        let start = code.find(standalone).unwrap();
        let second = code.rfind(standalone).unwrap();
        let owner = "sample:DefPathHash(1):<A as core::fmt::Debug>::fmt";
        let one = json!({"source":"lib.rs","start":start,"end":start+standalone.len(),"reason":DEBUG,"owners":[owner]});
        let two = json!({"source":"lib.rs","start":second,"end":second+standalone.len(),"reason":DEBUG,
            "owners":["sample:DefPathHash(2):<C as std::fmt::Debug>::fmt"]});
        let valid =
            json!({"decision":"application subset","original_sha256":emit::hash(&p.src)?,"candidates":[one,two]});
        let cuts = replay_cuts("sample", &p, &valid)?;
        assert_eq!(cuts.len(), 2);
        assert_eq!(cuts[1].range, second..second + standalone.len());
        for (field, value) in [
            ("source", json!("../src/lib.rs")),
            ("start", json!(start + 1)),
            ("end", json!(second + standalone.len())),
            ("owners", json!([])),
            ("owners", json!([owner, owner])),
            ("owners", json!(["sample:DefPathHash(1):<A as core::fmt::Display>::fmt"])),
            ("owners", json!(["other:DefPathHash(1):<A as core::fmt::Debug>::fmt"])),
            ("owners", json!(["sample:DefPathHash(2):<A as core::fmt::Debug>::fmt"])),
            ("reason", json!(MUTATE_ENV)),
        ] {
            let mut bad = valid.clone();
            bad["candidates"][0][field] = value;
            assert!(replay_cuts("sample", &p, &bad).is_err(), "{field}");
        }
        let mut bad = valid.clone();
        let offset = code.find(joined).unwrap();
        bad["candidates"][0]["start"] = json!(offset);
        bad["candidates"][0]["end"] = json!(offset + joined.len());
        assert!(replay_cuts("sample", &p, &bad).is_err());
        bad["candidates"][0]["reason"] = json!(UNWIND);
        assert!(replay_cuts("sample", &p, &bad)?.is_empty());
        fs::write(p.src.join("lib.rs"), format!("{code}\n"))?;
        assert!(replay_cuts("sample", &p, &valid).is_err());
        Ok(())
    }

    #[test]
    fn regenerates_the_same_packed_provider_after_debug_removal() -> Result<()> {
        let d = tempfile::tempdir()?;
        let src = d.path().join("src");
        fs::create_dir(&src)?;
        let derive = "#[derive(Debug)]";
        let code = format!(
            "{derive}\npub struct Extra;\n#[repr(C, packed)]\n#[derive(Clone,Copy)]\npub struct Wire {{ pub tag:u8, pub value:u32 }}\n"
        );
        fs::write(src.join("lib.rs"), &code)?;
        let p = graph::Package { src, external: true, edition: "2024".into(), ..Default::default() };
        let cut = json!({"source":"lib.rs","start":0,"end":derive.len(),"reason":DEBUG,
            "owners":["provider:DefPathHash(1):<Extra as core::fmt::Debug>::fmt"]});
        let report = json!({"libraries":{"provider":{"decision":"application subset","original_sha256":emit::hash(&p.src)?,"candidates":[cut]}}});
        let graph = Graph::from([("provider".into(), p)]);
        let root = d.path().join("packages");
        fs::create_dir(&root)?;
        let r = resolve::Resolver::new(&graph)?;
        let cuts = replay_cuts("provider", &graph["provider"], &report["libraries"]["provider"])?;
        let (projected, _) = local_check(&graph, &r, "provider", &cuts, d.path())?;
        let (label, _) = emit::generate(&root, "provider", &projected, &BTreeMap::new(), &r)?;
        ensure!(root.join(label.trim_start_matches("//")).join("packed.json").is_file());
        let labels = BTreeMap::from([("provider".to_owned(), label)]);
        let order = ["provider".to_owned()];
        let replay =
            |evidence| replay_libraries(&root, &graph, &order, evidence, &labels, &resolve::Resolver::new(&graph)?);
        replay(&report)?;
        assert!(replay(&json!({})).is_err());
        assert_eq!(fs::read_to_string(graph["provider"].src.join("lib.rs"))?, code);
        Ok(())
    }

    #[test]
    fn needs_full_matching_reach_record() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let run = tmp.path();
        let mut manifest =
            json!({"status":"succeeded","args":["reach"],"id":run.file_name().unwrap().to_str(),"sha256":{}});
        for name in ["probes.json", "summary.json", "report.json"] {
            let data = if name == "report.json" { json!({"target":graph::TARGET,"validated":true}) } else { json!({}) };
            crate::save_json(&run.join(name), &data)?;
            manifest["sha256"][name] = json!(reports::digest(&run.join(name))?);
        }
        crate::save_json(&run.join("invocation.json"), &manifest)?;
        check(run)?;
        let report = json!({"target":graph::TARGET,"validated":true,"cell_layouts":{"slots":["layout"]}});
        crate::save_json(&run.join("report.json"), &report)?;
        manifest["sha256"]["report.json"] = json!(reports::digest(&run.join("report.json"))?);
        let update = |manifest: &Value| crate::save_json(&run.join("invocation.json"), manifest);
        update(&manifest)?;
        assert!(check(run).is_err());
        manifest["tools"]["reach_adapter_sha256"] = json!("earlier observer");
        update(&manifest)?;
        assert!(check(run).is_err());
        manifest["tools"]["reach_adapter_sha256"] = json!(reports::digest_bytes(resolve::CAPTURE));
        update(&manifest)?;
        check(run)?;
        fs::write(run.join("probes.json"), "null")?;
        assert!(check(run).is_err());
        Ok(())
    }
}
