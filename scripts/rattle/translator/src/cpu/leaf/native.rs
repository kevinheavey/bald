//! Stage the Rust half of the import. The dependency has to work from
//! its own locked sources even when a reduced Rattle version also exists.
use super::*;
use crate::{
    emit,
    graph::{Graph, ident as crate_name},
};

pub(super) struct Native {
    pub name: String,
    pub rules: String,
    pub body: String,
    pub report: Value,
}

fn eligible(p: &Package) -> Result<()> {
    ensure!(
        matches!(p.edition.as_str(), "2018" | "2021" | "2024")
            && p.profile["debug_assertions"] == false
            && p.profile["overflow_checks"] == false
            && p.profile["opt_level"] == "3"
            && p.profile["panic"] == "unwind"
            && p.target_env.as_deref() == Some("gnu")
            && p.script.is_none()
            && p.target_features == [r#"target_feature="fxsr""#, r#"target_feature="sse""#, r#"target_feature="sse2""#]
            && p.features
                .iter()
                .all(|f| !f.is_empty() && f.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')),
        "native Rust module requires a script-free, optimized x86-64 GNU release unit"
    );
    Ok(())
}

fn rule(target: &str, name: &str, dir: &str, p: &Package, deps: &[&str]) -> String {
    format!(
        r#"rust_library(
    name = "{target}",
    crate_name = "{name}",
    crate_root = "{dir}/lib.rs",
    srcs = glob(["{dir}/**/*.rs"]),
    edition = "{}",
    crate_features = {},
    rustc_flags = ["--cap-lints=allow", "-Copt-level=3", "-Cdebug-assertions=no", "-Coverflow-checks=no"],
    deps = {},
)
"#,
        p.edition,
        json!(p.features),
        json!(deps)
    )
}

fn dependency(root: &Path, key: &str, unit: &Package, metadata: &Path) -> Result<(String, String, Value)> {
    eligible(unit)?;
    let id = crate_name(key);
    ensure!(
        ident(&id)
            && unit.deps.is_empty()
            && unit.resource_digests.is_empty()
            && unit.binaries.is_empty()
            && unit.blockers.is_empty(),
        "native dependency needs a standalone Rust library"
    );
    // The native build takes the original Cargo source. The application
    // may already have compiled a smaller version under this same crate
    // name. Rebuilding that metadata in place invalidates every dependent
    // carrying its old hash, including users unrelated to this module.
    let mut original_unit = unit.clone();
    if let Some(source) = original_unit.cargo_source.take() {
        original_unit.src = source;
    }
    let graph = Graph::from([(key.to_owned(), original_unit)]);
    let resolver = Resolver::new(&graph)?;
    let unit = &graph[key];
    let src = root.join("cpu_dep");
    emit::copy(&unit.src, &src)?;
    let original = emit::hash(&src)?;
    // Only erase public reexports of host proc macros, with the existing
    // compiler checks for the original and detached crate. Rust clients of
    // this private dependency cannot reach the procedural macros.
    let edits = crate::procedures::apply(&src, &id, unit, &resolver)?;
    ensure!(
        edits.iter().all(|e| e["rule"] == "host derive import" && e["fixed_width"] == true),
        "native dependency needs changes beyond a host macro reexport"
    );
    ensure!(
        resolver.cpu_native(&id, unit, &src, "", None, None)? == "dependency-complete\n",
        "native dependency has separate storage, assembly or foreign symbols"
    );
    resolver.cpu_native(&id, unit, &src, "", None, Some(metadata))?;
    let report = json!({"package":key, "package_id":unit.package_id, "source_sha256":original,
        "edition":unit.edition,"features":unit.features,"edits":edits,"host_sha256":emit::hash(&src)?});
    let build = rule("cpu_module_dep", &id, "cpu_dep", unit, &[]);
    Ok((id, build, report))
}

pub(super) fn stage(root: &Path, id: &str, p: &Package, r: &Resolver<'_>, kernel: &Kernel) -> Result<Native> {
    eligible(p)?;
    let name = format!("cpu_module_{id}");
    let host = root.join("cpu_host");
    fs::create_dir(&host)?;
    fs::write(host.join(kernel.file()), &kernel.original)?;
    let adapter = format!(
        "mod {};\n#[inline]\npub unsafe fn {} {{\n    unsafe {{ {}::{}(output, input) }}\n}}\n",
        kernel.module,
        kernel.signature(),
        kernel.module,
        kernel.name
    );
    fs::write(host.join("lib.rs"), &adapter)?;
    let temp = tempfile::tempdir()?;
    let metadata = temp.path().join("libnative_dep.rmeta");
    let mut rules = String::new();
    let mut labels = vec![];
    let mut report = json!({"adapter_sha256":digest_bytes(adapter.as_bytes()),"name":name});
    let keys = p.deps.difference(&p.test_deps).collect::<Vec<_>>();
    let dep = match keys.as_slice() {
        [] => None,
        [key] => {
            let (external, build, info) = dependency(root, key, r.cpu_dependency(key)?, &metadata)?;
            ensure!(
                p.extern_name(key) == external && external != name && id != "cpu_module_dep",
                "native dependency has a conflicting name"
            );
            rules.push_str(&build);
            labels.push(":cpu_module_dep");
            report["dependency"] = info;
            Some(external)
        }
        _ => anyhow::bail!("native module has multiple direct dependencies"),
    };
    rules.push_str(&rule(&name, &name, "cpu_host", p, &labels));
    let text = r.cpu_native(&name, p, &host, &kernel.owner, dep.as_deref().map(|d| (d, metadata.as_path())), None)?;
    let checked = evidence(&host, kernel, &text)?;
    ensure!(
        checked.calls.len() == 1
            && checked.calls.first().unwrap().2 == format!("::{}", kernel.name)
            && !checked.body.is_empty(),
        "native wrapper does not call the selected function directly"
    );
    report["body_mir_sha256"] = json!(digest_bytes(checked.body.as_bytes()));
    report["host_sha256"] = json!(emit::hash(&host)?);
    Ok(Native { name, rules, body: checked.body, report })
}
