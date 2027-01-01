//! Consume target build-script results from the pinned Cargo. Never infer
//! directives from build.rs source or reuse an unrelated host invocation.
use crate::graph::{self, Graph, Package, TARGET};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader, Seek},
    path::{Path, PathBuf},
    process::Command,
};

pub(crate) mod archive;
pub(crate) mod binary_link;
pub(crate) mod preload;
pub(crate) mod select;
mod templates;

pub const PENDING: &str = "build script pending";
#[derive(Debug, Clone)]
pub struct Output {
    dir: PathBuf,
    pub cfgs: Vec<String>,
    pub env: BTreeMap<String, String>,
    archive: Option<archive::Library>,
}
impl Output {
    pub fn report(&self) -> Value {
        let mut value = json!({"cfgs":self.cfgs,"env_keys":self.env.keys().collect::<Vec<_>>()});
        if let Some(library) = &self.archive {
            value["native_archive"] = library.report();
        }
        value
    }

    fn fingerprint(&self) -> Result<Value> {
        ensure!(self.dir.is_dir() && !self.dir.is_symlink(), "invalid build output directory");
        Ok(json!({
            "cfgs":self.cfgs,
            "environment_sha256":crate::reports::digest_bytes(&serde_json::to_vec(&self.env)?),
            "out_dir_sha256":crate::emit::hash(&self.dir)?,
        }))
    }
    fn read(m: &Value) -> Result<Self> {
        let dir = PathBuf::from(m["out_dir"].as_str().context("missing OUT_DIR")?);
        // Cargo omits link arguments from its JSON messages. Inspect the
        // corresponding cached stdout even when this invocation was fresh.
        let log =
            fs::read_to_string(dir.with_file_name("run/stdout")).context("cannot verify Cargo build directives")?;
        let archive = archive::read(&dir, m, &log).context("native link requirements")?;
        for line in log.lines() {
            let Some(d) = line.trim().strip_prefix("cargo:") else { continue };
            let key = d.trim_start_matches(':').split('=').next().unwrap();
            if archive.is_some() && matches!(key, "rustc-link-lib" | "rustc-link-search") {
                continue;
            }
            if key.starts_with("rustc-") && !matches!(key, "rustc-env" | "rustc-cfg" | "rustc-check-cfg") {
                bail!("unsupported Cargo directive {key}");
            }
        }
        let mut env = BTreeMap::new();
        for (k, v) in serde_json::from_value::<Vec<(String, String)>>(m["env"].clone())? {
            ensure!(
                k != "OUT_DIR" && !Path::new(&v).is_absolute() && !v.contains(dir.to_string_lossy().as_ref()),
                "unsupported build environment entry {k}"
            );
            env.insert(k, v);
        }
        Ok(Self { dir, cfgs: serde_json::from_value(m["cfgs"].clone())?, env, archive })
    }
}

/// A private Cargo test build may enable the selected features on one of
/// its shared dependencies. Require its target build script to reproduce
/// the captured cfgs, environment and output files too.
pub(crate) fn test_script_inputs(msg: &Value, selected: &Output) -> Result<Value> {
    ensure!(target_file(msg["out_dir"].as_str().context("missing test build output")?), "wrong test build target");
    let actual = Output::read(msg)?;
    ensure!(actual.archive.is_none() && selected.archive.is_none(), "unsupported native archive in shared test input");
    let inputs = actual.fingerprint()?;
    ensure!(inputs == selected.fingerprint()?, "different shared test build outputs");
    Ok(inputs)
}

/// Bind a captured package to the actual inputs outside its source tree.
/// Keep ephemeral Cargo paths and environment values out of reports.
pub fn build_inputs(p: &Package) -> Result<Value> {
    if let Some(plan) = &p.binary_link {
        ensure!(p.script.is_none() && p.procedures.is_empty() && p.binaries.len() == 1, "mixed binary build inputs");
        return Ok(json!({"binary_link":plan.checked_report()?}));
    }
    if p.script.is_none() && p.procedures.is_empty() {
        return Ok(Value::Null);
    }
    let build_script = p.script.as_ref().map(Output::fingerprint).transpose()?;
    Ok(json!({"build_script":build_script,"host_macros":p.procedures}))
}

#[test]
fn build_inputs_follow_the_content() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let record = |name: &str, data: &str, env: &str, cfg: &str| -> Result<_> {
        let dir = tmp.path().join(name);
        fs::create_dir_all(dir.join("nested"))?;
        fs::write(dir.join("nested/generated.rs"), data)?;
        let script =
            Output { dir, cfgs: vec![cfg.into()], env: BTreeMap::from([("VALUE".into(), env.into())]), archive: None };
        build_inputs(&Package { script: Some(script), ..Default::default() })
    };
    let original = record("a", "one", "private-environment", "flag")?;
    assert!(!original.to_string().contains("private-environment"));
    assert_eq!(original, record("b", "one", "private-environment", "flag")?);
    assert_ne!(original, record("b", "two", "private-environment", "flag")?);
    assert_ne!(original, record("b", "one", "changed", "flag")?);
    assert_ne!(original, record("b", "one", "private-environment", "other")?);
    Ok(())
}
pub fn environment(p: &Package) -> impl Iterator<Item = (&str, &std::ffi::OsStr)> {
    p.script.iter().flat_map(|s| {
        s.env
            .iter()
            .map(|(k, v)| (k.as_str(), std::ffi::OsStr::new(v)))
            .chain(std::iter::once(("OUT_DIR", s.dir.as_os_str())))
    })
}

fn target_file(path: &str) -> bool {
    // Pinned Cargo uses <triple>/<profile>/build/<name>/<hash>/out[/file].
    let p = Path::new(path);
    p.ancestors().nth(if p.ends_with("out") { 5 } else { 6 }).and_then(Path::file_name) == Some(TARGET.as_ref())
}
pub fn collect(repo: &Path, graph: &mut Graph, roots: &[String], test: bool, flags: &[String]) -> Result<Value> {
    if !graph.values().any(|p| p.blockers.contains(PENDING) || !p.procedures.is_empty()) {
        return Ok(json!({"checked":false, "scripts":[]}));
    }
    let mut cmd = Command::new("cargo");
    cmd.current_dir(repo).args([
        "check",
        "--locked",
        "--message-format=json",
        "--keep-going",
        "--jobs=3",
        "--target",
        TARGET,
    ]);
    if test {
        cmd.args(["--lib", "--tests"]);
        if !flags.iter().any(|f| f == "--release") {
            cmd.args(["--profile", "test"]);
        }
    }
    graph::select(&mut cmd, roots, flags);
    let mut messages = tempfile::tempfile()?;
    let status = cmd.stdout(messages.try_clone()?).status()?;
    messages.rewind()?;
    if !status.success() {
        eprintln!(
            "Cargo check failed ({status}). Only matching successful target artifacts can supply script results."
        );
    }
    let mut report = import(graph, messages)?;
    report["checked"] = json!(true);
    report["successful"] = json!(status.success());
    Ok(report)
}

// Retain the evidence for rejected build scripts as well as accepted
// ones. Cargo JSON alone lacks e.g. rustc-link-arg-bin, which controls
// the allocator exports on the final executable. Do not publish the
// environment values or assume that an observed directive was applied.
fn evidence(msg: &Value) -> Result<Value> {
    let path = msg["out_dir"].as_str().context("missing build output path")?;
    let dir = Path::new(path);
    let log = fs::read_to_string(dir.with_file_name("run/stdout")).ok();
    let args = log.as_deref().map(|s| {
        s.lines()
            .filter_map(|line| {
                let directive = line.trim().strip_prefix("cargo:")?.trim_start_matches(':');
                let key = directive.split('=').next()?;
                (key.starts_with("rustc-link-") || key == "rustc-flags").then(|| directive.replace(path, "$OUT_DIR"))
            })
            .collect::<Vec<_>>()
    });
    let env: Vec<(String, String)> = serde_json::from_value(msg["env"].clone())?;
    let linked: Vec<String> = serde_json::from_value(msg["linked_paths"].clone())?;
    Ok(json!({
        "package_id":msg["package_id"],"target":target_file(path),
        "cfgs":msg["cfgs"],"env_keys":env.iter().map(|(k,_)|k).collect::<Vec<_>>(),
        "linked_libs":msg["linked_libs"],"linked_paths":linked.iter().map(|v|v.replace(path, "$OUT_DIR")).collect::<Vec<_>>(),
        "link_directives":args,
        "stdout_sha256":log.as_deref().map(|s|crate::reports::digest_bytes(s.as_bytes())),
    }))
}

pub fn import(graph: &mut Graph, messages: fs::File) -> Result<Value> {
    let mut outputs = BTreeMap::<String, Vec<Value>>::new();
    let mut artifacts = BTreeMap::<String, Vec<Value>>::new();
    let mut tools = BTreeMap::<String, Vec<Value>>::new();
    let mut scripts = vec![];
    for line in BufReader::new(messages).lines() {
        let msg: Value = serde_json::from_str(&line?)?;
        let Some(id) = msg["package_id"].as_str() else { continue };
        match msg["reason"].as_str() {
            Some("build-script-executed") => {
                let item = evidence(&msg)?;
                if item["target"] == true {
                    outputs.entry(id.into()).or_default().push(msg);
                }
                scripts.push(item);
            }
            Some("compiler-artifact") if msg["target"]["kind"][0] == "proc-macro" => {
                tools.entry(id.into()).or_default().push(msg);
            }
            Some("compiler-artifact")
                if matches!(msg["target"]["kind"][0].as_str(), Some("lib" | "bin"))
                    && target_file(msg["filenames"][0].as_str().unwrap_or_default()) =>
            {
                artifacts.entry(id.into()).or_default().push(msg);
            }
            _ => {}
        }
    }
    crate::procedures::collect(graph, tools, &artifacts);
    for p in graph.values_mut().filter(|p| p.blockers.contains(PENDING)) {
        p.blockers.remove(PENDING);
        let result = (|| {
            let Some([msg]) = outputs.get(&p.package_id).map(Vec::as_slice) else {
                bail!("missing or ambiguous target build-script output")
            };
            // cargo check --tests may emit both a normal and a test library.
            // Only the requested unit is evidence that its build succeeded.
            let mut matches = artifacts.get(&p.package_id).into_iter().flatten().filter(|a| {
                a["profile"]["test"] == p.test
                    && a["target"]["src_path"].as_str().map(Path::new).is_some_and(|path| {
                        if p.binaries.is_empty() {
                            a["target"]["kind"][0] == "lib" && path == p.src.join("lib.rs")
                        } else {
                            a["target"]["kind"][0] == "bin" && p.binaries.contains(path)
                        }
                    })
            });
            let artifact = matches.next().context("missing successful target library artifact for selected mode")?;
            ensure!(matches.next().is_none(), "ambiguous target library artifacts");
            ensure!(artifact["features"] == json!(p.features), "mismatched target build features");
            for key in ["opt_level", "debug_assertions", "overflow_checks"] {
                ensure!(
                    !p.profile[key].is_null() && artifact["profile"][key] == p.profile[key],
                    "mismatched target profile: {key}"
                );
            }
            if p.binaries.len() == 1
                && let Some(plan) = binary_link::capture(p, msg, artifact).context("checking rustc-link-arg-bin")?
            {
                return Ok((None, Some(plan)));
            }
            Ok((Some(Output::read(msg)?), None))
        })();
        match result {
            Ok((output, link)) => {
                p.script = output;
                p.binary_link = link;
            }
            Err(e) => {
                p.blockers.insert(format!("build script: {e:#}"));
            }
        }
    }
    scripts.sort_by_cached_key(Value::to_string);
    Ok(json!({"scripts":scripts}))
}

mod generated;
use std::ops::Range;
use syn::{Expr, Meta, Token, ext::IdentExt, parse::Parser, punctuated::Punctuated, spanned::Spanned, visit::Visit};

type Edits = Vec<(Range<usize>, String)>;
mod locations;
#[cfg(test)]
use locations::location_dependent;
pub(crate) use locations::{
    check_dispatch_locations, check_forward_locations, check_input_locations, check_locations,
    check_projected_locations, check_read_locations, check_staged_locations,
};

fn replace(text: &mut String, mut edits: Edits) {
    edits.sort_by_key(|(range, _)| range.start);
    for (range, value) in edits.into_iter().rev() {
        text.replace_range(range, &value);
    }
}

fn key(m: &Meta) -> Result<(String, Option<String>)> {
    let name = m.path().get_ident().context("qualified cfg")?.unraw().to_string();
    match m {
        Meta::Path(_) => Ok((name, None)),
        Meta::NameValue(n) => {
            if let Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(v), .. }) = &n.value {
                Ok((name, Some(v.value())))
            } else {
                bail!("unsupported cfg value")
            }
        }
        _ => bail!("unsupported build cfg"),
    }
}
type Keys = BTreeSet<(String, Option<String>)>;
fn single(input: syn::parse::ParseStream<'_>) -> syn::Result<Meta> {
    let predicate = input.parse()?;
    input.parse::<Option<Token![,]>>()?;
    Ok(predicate)
}
fn named(path: &syn::Path, name: &str) -> bool {
    path.get_ident().is_some_and(|s| s.unraw() == name)
}
fn predicate(m: &Meta, keys: &Keys, edits: &mut Edits) -> Result<()> {
    if let Meta::List(list) = m {
        ensure!(["any", "all", "not"].iter().any(|n| named(&list.path, n)), "unsupported cfg operator");
        for child in list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)? {
            predicate(&child, keys, edits)?;
        }
    } else {
        let input = key(m)?;
        if keys.contains(&input) {
            edits.push((m.span().byte_range(), "all()".into()));
        } else if input.0 == "target_env" && keys.iter().any(|(name, _)| name == "target_env") {
            // Rattle sets the empty environment on Linux, while Rust
            // selects the GNU environment. Handle both sides of the
            // distinction, including an explicit test of the empty string.
            edits.push((m.span().byte_range(), "any()".into()));
        }
    }
    Ok(())
}
fn attribute(meta: &Meta, keys: &Keys, edits: &mut Edits) -> Result<()> {
    if let Meta::List(list) = meta {
        if named(&list.path, "cfg") {
            predicate(&list.parse_args_with(single)?, keys, edits)?
        }
        if named(&list.path, "cfg_attr") {
            let args = list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)?;
            predicate(args.first().context("missing cfg_attr predicate")?, keys, edits)?;
            for arg in args.iter().skip(1) {
                attribute(arg, keys, edits)?
            }
        }
    }
    Ok(())
}
// Macro definitions can contain #[cfg($predicate)] or #[ $attribute ].
// Only parse concrete predicates that mention a configured key.
fn mentions(stream: proc_macro2::TokenStream, keys: &Keys) -> bool {
    use proc_macro2::TokenTree as T;
    stream.into_iter().any(|t| match t {
        T::Ident(i) => keys.iter().any(|(k, _)| i.unraw() == k.as_str()),
        T::Group(g) => mentions(g.stream(), keys),
        _ => false,
    })
}
fn scan(
    stream: proc_macro2::TokenStream,
    keys: &Keys,
    edits: &mut Edits,
    calls: &mut Vec<(usize, Range<usize>)>,
    mut definitions: Option<&mut templates::Definitions<'_>>,
) -> Result<()> {
    use proc_macro2::{Delimiter, TokenTree as T};
    let tokens = stream.into_iter().collect::<Vec<_>>();
    for (i, t) in tokens.iter().enumerate() {
        let T::Group(g) = t else { continue };
        match &tokens[..i] {
            [.., T::Ident(mac), T::Punct(bang), T::Ident(name)]
                if mac == "macro_rules" && bang.as_char() == '!' && mentions(g.stream(), keys) =>
            {
                let defs = definitions.as_deref_mut().context("nested cfg macro definition")?;
                templates::plan(&name.to_string(), g, keys, edits, defs)
                    .with_context(|| format!("checking cfg in macro {name}"))?;
            }
            [.., T::Ident(n), T::Punct(p)] if n.unraw() == "cfg" && p.as_char() == '!' => {
                if mentions(g.stream(), keys) {
                    let before = edits.len();
                    predicate(&single.parse2(g.stream())?, keys, edits)?;
                    if edits.len() != before {
                        calls.push((n.span().byte_range().start, before..edits.len()));
                    }
                }
            }
            [.., T::Punct(p)] if p.as_char() == '#' && g.delimiter() == Delimiter::Bracket => {
                if mentions(g.stream(), keys) {
                    attribute(&syn::parse2(g.stream())?, keys, edits)?
                }
            }
            [.., T::Punct(h), T::Punct(b)]
                if h.as_char() == '#' && b.as_char() == '!' && g.delimiter() == Delimiter::Bracket =>
            {
                if mentions(g.stream(), keys) {
                    attribute(&syn::parse2(g.stream())?, keys, edits)?
                }
            }
            _ => scan(g.stream(), keys, edits, calls, definitions.as_deref_mut())?,
        }
    }
    Ok(())
}
pub fn stage(src: &Path, p: &Package, id: &str, resolver: &crate::resolve::Resolver<'_>) -> Result<Vec<Value>> {
    let mut keys = p
        .target_features
        .iter()
        .chain(p.script.iter().flat_map(|s| &s.cfgs))
        .map(|cfg| key(&syn::parse_str(cfg)?))
        .collect::<Result<Keys>>()?;
    if let Some(env) = &p.target_env {
        ensure!(!keys.iter().any(|(k, _)| k == "target_env"), "conflicting target environment");
        keys.insert(("target_env".into(), Some(env.clone())));
    }
    if p.script.is_none() && keys.is_empty() {
        return Ok(vec![]);
    }
    let mut changes = archive::source::prepare(src, id, p, resolver)?;
    changes.extend(generated::stage(src, p, id, resolver)?);
    let mut pending = vec![];
    let mut definitions = vec![];
    let mut unresolved = vec![];
    let mut tracks_callers = false;

    let mut dirs = vec![src.to_owned()];
    while let Some(dir) = dirs.pop() {
        let mut paths = fs::read_dir(dir)?.map(|e| e.map(|e| e.path())).collect::<std::io::Result<Vec<_>>>()?;
        paths.sort();
        for path in paths {
            if path.is_dir() {
                dirs.push(path);
                continue;
            }
            if !path.extension().is_some_and(|x| x == "rs") {
                continue;
            }
            let file = path.strip_prefix(src)?;
            let text = fs::read_to_string(&path)?;
            tracks_callers |= text.contains("track_caller");
            if text.contains("cfg") && keys.iter().any(|(k, _)| text.contains(k)) {
                let mut edits = vec![];
                let mut calls = vec![];
                let offset = definitions.len();
                let scan_result = text
                    .parse()
                    .map_err(|_| anyhow::anyhow!("invalid cfg input {}", file.display()))
                    .and_then(|tokens| {
                        scan(
                            tokens,
                            &keys,
                            &mut edits,
                            &mut calls,
                            Some(&mut templates::Definitions { source: &text, changed: &mut definitions }),
                        )
                    })
                    .map_err(|e| {
                        let line = e.downcast_ref::<syn::Error>().map(|e| e.span().start().line);
                        let location = line
                            .map(|l| format!("{}:{l}", file.display()))
                            .unwrap_or_else(|| file.display().to_string());
                        e.context(format!("unsupported cfg syntax in {location}"))
                    });
                if let Err(error) = scan_result {
                    definitions.truncate(offset);
                    unresolved.push((path, error));
                    continue;
                }
                if !edits.is_empty() {
                    pending.push((path, text, edits, calls));
                }
            }
        }
    }
    crate::emit::omit_unread(src, id, p, resolver, &mut changes, "omit unread cfg source", unresolved)?;
    if pending.is_empty() {
        return Ok(changes);
    }
    // A cfg can select the implementation in one module while a nested
    // test in another module uses track_caller. Compare resolved call sites
    // in both modes, including test-only calls, across just this step.
    let first_cfg = changes.len();
    let calls_before = if tracks_callers {
        Some([resolver.forward(id, p, src, false)?, resolver.forward(id, p, src, true)?])
    } else {
        None
    };
    let env_change = pending.iter().any(|(_, text, edits, _)| {
        edits.iter().any(|(r, _)| text[r.clone()].trim_start_matches("r#").starts_with("target_env"))
    });
    let calls = pending.iter().any(|(_, _, _, calls)| !calls.is_empty());
    let extra = if env_change || calls {
        // A cfg! may occur only in tests, or refer to a different macro
        // in each build. Never treat the other mode as inactive just
        // because this compilation did not expand its invocation.
        let (expanded, _) =
            crate::test_scope::TestScope::inspect(id, p, resolver, || resolver.expansion(id, p, src, !p.test, false))?;
        let expanded = expanded.context("cfg expansion requires both Rust configurations")?;
        let mir = resolver.qualified_mir(id, p, src, !p.test)?;
        Some((expanded, mir))
    } else {
        None
    };
    let mut records =
        if calls { resolver.inspect(id, p, src).context("checking cfg! macro provenance")? } else { String::new() };
    if calls {
        records.push('\n');
        records.push_str(&resolver.inspect_mode(id, p, src, !p.test)?);
    }
    let builtin = records.lines().filter_map(|l| l.strip_prefix("cfg\t")).collect::<BTreeSet<_>>();
    let before = resolver.expanded(id, p, src).context("expanding original cfg input")?;
    let mir = if definitions.is_empty() && extra.is_none() { None } else { Some(resolver.mir(id, p, src)?) };
    let mut staged = vec![];
    let mut probe = false;
    for (path, mut text, edits, calls) in pending {
        let mut unresolved = BTreeSet::new();
        for (offset, indices) in calls {
            if !builtin.contains(format!("{}:{offset}", path.display()).as_str()) {
                unresolved.extend(indices);
            }
        }
        // Disabled code has no HIR. Try an invalid predicate in private
        // staging only. Active builtins must fail expansion, and macro data
        // must expand identically. Never publish edits to unresolved calls.
        if !unresolved.is_empty() {
            probe = true;
            let mut trial = text.clone();
            replace(&mut trial, unresolved.iter().map(|&i| (edits[i].0.clone(), "?".into())).collect());
            fs::write(&path, trial)?;
        }
        let edits: Edits =
            edits.into_iter().enumerate().filter_map(|(i, e)| (!unresolved.contains(&i)).then_some(e)).collect();
        if !edits.is_empty() {
            changes.push(json!({"kind":"build cfg","file":path.strip_prefix(src)?,"predicates":edits.iter().map(|(r,_)|&text[r.clone()]).collect::<Vec<_>>()}));
            replace(&mut text, edits);
        }
        staged.push((path, text));
    }
    if probe {
        let message = "shadowed, opaque or unresolved cfg! affects macro expansion";
        ensure!(before == resolver.expanded(id, p, src).context(message)?, "{message}");
        if let Some((expected, _)) = &extra {
            ensure!(*expected == resolver.expansion(id, p, src, !p.test, false).context(message)?, "{message}");
        }
    }
    for (path, text) in staged {
        fs::write(path, text)?;
    }
    // Attributes can also be tokens inside a macro.
    let after = resolver.expanded(id, p, src).context("expanding staged cfg input")?;
    ensure!(
        templates::normalized(before, &definitions, false)? == templates::normalized(after, &definitions, true)?,
        "cfg rewrite changes expanded Rust (opaque tokens or source locations)"
    );
    if let Some(before) = mir {
        ensure!(before == resolver.mir(id, p, src)?, "cfg template rewrite changes Rust MIR");
    }
    if let Some((expanded, mir)) = extra {
        let after = resolver.expansion(id, p, src, !p.test, false)?;
        ensure!(
            templates::normalized(expanded, &definitions, false)? == templates::normalized(after, &definitions, true)?,
            "cfg rewrite changes the other Rust configuration"
        );
        ensure!(mir == resolver.qualified_mir(id, p, src, !p.test)?, "cfg rewrite changes Rust MIR");
    }
    if env_change {
        let normal = if p.binaries.is_empty() { "library" } else { "binary" };
        changes.push(json!({"kind":"target environment","rule":"target environment","classification":"compatibility",
            "value":p.target_env,"checked":[normal,"test"]}));
    }
    if let Some(before) = calls_before {
        let after = [resolver.forward(id, p, src, false)?, resolver.forward(id, p, src, true)?];
        let count = check_forward_locations(&p.src, src, &before[0], Some(&before[1]), &after)?;
        for change in &mut changes[first_cfg..] {
            change["tracked_references"] = json!(count);
        }
    }
    Ok(changes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cfg_checks_nested_test_callers() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let p = Package {
            src: root.join("original"),
            edition: "2024".into(),
            target_features: vec!["target_feature=\"sse2\"".into()],
            ..Default::default()
        };
        let graph = Graph::new();
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let original = r#"mod features;
#[cfg(test)]
#[test]
fn probe() {
    #[track_caller]
    fn at<T>() {}
    at::<u16>();
}
"#;
        for (idx, source) in [
            original.to_owned(),
            original.replace("    at::<u16>();", r#"    if cfg!(target_feature="sse2") { at::<u16>(); }"#),
            original.replace("    at::<u16>();", "#[cfg(target_feature=\"sse2\")] { at::<u16>(); }"),
        ]
        .iter()
        .enumerate()
        {
            let src = root.join("stage");
            for dir in [&src, &p.src] {
                fs::create_dir_all(dir)?;
                fs::write(dir.join("lib.rs"), source)?;
                fs::write(dir.join("features.rs"), "#[cfg(target_feature=\"sse2\")] pub struct Vector;")?;
            }
            let result = stage(&src, &p, "example", &resolver);
            if idx == 0 {
                let edits = result?;
                ensure!(
                    edits.len() == 1 && edits[0]["tracked_references"].as_u64().is_some_and(|n| n >= 1),
                    "{edits:?}"
                );
            } else {
                let error = format!("{:#}", result.unwrap_err());
                ensure!(error.contains("track_caller"), "{error}");
            }
        }
        Ok(())
    }

    #[test]
    fn resolves_cfg_in_the_other_build() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path();
        let graph = Graph::new();
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let file = src.join("lib.rs");
        for test in [false, true] {
            let p = Package {
                src: src.into(),
                edition: "2024".into(),
                test,
                target_features: vec!["target_feature=\"sse2\"".into()],
                ..Default::default()
            };
            let prefix = if test { "#[cfg(not(test))]" } else { "#[cfg(test)]" };
            fs::write(&file, format!(r#"{prefix} pub fn enabled()->bool {{cfg!(target_feature="sse2")}}"#))?;
            let edits = stage(src, &p, "sample", &resolver)?;
            ensure!(edits.len() == 1 && edits[0]["kind"] == "build cfg");
            ensure!(fs::read_to_string(&file)?.contains("cfg!(all())"));
            fs::write(
                &file,
                format!(
                    r#"{prefix} macro_rules! cfg {{ ($($v:tt)*)=>{{stringify!($($v)*)}}; }}
                {prefix} pub const TEXT:&str=cfg!(target_feature="sse2");"#
                ),
            )?;
            let error = format!("{:#}", stage(src, &p, "sample", &resolver).unwrap_err());
            ensure!(error.contains("shadowed, opaque or unresolved cfg!"), "{error}");
        }
        Ok(())
    }

    #[test]
    fn cfg_syntax_in_unselected_files_needs_an_input_check() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path();
        let file = src.join("lib.rs");
        let other = src.join("other.rs");
        let p = Package {
            src: src.to_owned(),
            edition: "2024".into(),
            target_env: Some("gnu".into()),
            ..Default::default()
        };
        let g = Graph::new();
        let r = crate::resolve::Resolver::new(&g)?;
        let body = r#"
macro_rules! discard { ($($t:tt)*) => {} }
discard! { #[cfg(any(unix), any(target_env = "gnu"))] fn inactive() {} }
"#;
        fs::write(&other, body)?;
        // Opaque tokens are valid macro input even though the predicate
        // would not be valid outside the macro. Keep all active uses blocked.
        for input in [
            "mod other;",
            "#[cfg(test)] mod other;",
            r#"pub const TEXT: &str = include_str!("other.rs");"#,
            r#"#[cfg(test)] const BYTES:&[u8]=include_bytes!("other.rs");"#,
        ] {
            fs::write(&file, input)?;
            let error = stage(src, &p, "case", &r).unwrap_err();
            assert!(format!("{error:#}").contains("unsupported cfg syntax in other.rs"), "{error:#}");
            assert_eq!(fs::read_to_string(&other)?, body);
        }
        fs::write(
            &file,
            r#"#[cfg(target_arch="mips")] mod other;
#[cfg(r#target_env="gnu",)] pub const ON:bool=cfg!(r#target_env="gnu",);"#,
        )?;
        let changes = stage(src, &p, "case", &r)?;
        assert!(changes.iter().any(|v| v["kind"] == "omit unread cfg source"
            && v["file"] == "other.rs"
            && v["sha256"] == crate::reports::digest_bytes(body.as_bytes())
            && v["checked"] == json!(["library", "test"])));
        assert!(!other.exists());
        let staged = fs::read_to_string(&file)?;
        assert!(!staged.contains("target_env") && staged.contains("cfg!(all(),)"), "{staged}");
        Ok(())
    }
    #[test]
    fn target_environment_keeps_gnu_and_disables_empty_in_both_modes() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let src = tmp.path();
        let graph = Graph::new();
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let input = r#"
#[cfg(target_env="gnu")]
pub const ON: bool = true;
#[cfg(target_env="")]
compile_error!("Rattle chose the empty environment");
#[cfg_attr(target_env="musl",cfg(any()))]
pub fn check()->bool { cfg!(target_env="gnu") && !cfg!(target_env="") }
#[cfg(test)]
pub fn check_test()->bool { cfg!(not(target_env="")) }
macro_rules! pick {
    ($($i:item)*) => { $(#[cfg(target_env="gnu")] $i)* };
}
pick!(pub fn picked()->bool{ON});
"#;
        let file = src.join("lib.rs");
        let p =
            Package { src: src.into(), edition: "2024".into(), target_env: Some("gnu".into()), ..Default::default() };
        for test in [false, true] {
            let p = Package { test, ..p.clone() };
            fs::write(&file, input)?;
            let updates = stage(src, &p, "sample", &resolver)?;
            assert!(updates.iter().any(|v| v["kind"] == "target environment"));
            let output = fs::read_to_string(&file)?;
            assert!(!output.contains("target_env"), "{output}");
            assert!(output.contains("#[cfg(any())]\ncompile_error!"));
            assert!(output.contains("cfg!(all()) && !cfg!(any())"));
            assert!(output.contains("cfg!(not(any()))"));
        }
        fs::write(&file, r#"#[cfg(test)] pub fn observed()->&'static str { stringify!(#[cfg(target_env="gnu")]) }"#)?;
        let err = stage(src, &p, "sample", &resolver).unwrap_err();
        assert!(format!("{err:#}").contains("other Rust configuration"), "{err:#}");
        Ok(())
    }

    #[test]
    fn caller_bindings_need_resolved_locals_including_test_only_code() -> Result<()> {
        let t = tempfile::tempdir()?;
        let src = t.path();
        let graph = Graph::new();
        let r = crate::resolve::Resolver::new(&graph)?;
        let p = Package { src: src.into(), edition: "2024".into(), ..Default::default() };
        let run = |s: &str| -> Result<()> {
            fs::write(src.join("lib.rs"), s)?;
            check_staged_locations(src, "fixture", &p, &r)
        };
        let local = "// é\r\nfn f(caller:u32)->u32 { let r#caller=caller+1; r#caller }\r\n";
        run(&format!("{local}#[cfg(test)] fn g(){{let caller=42; assert_ne!(caller,0);}}"))?;
        assert!(check_locations(src).is_err());
        for other in [
            "fn g(){let _=std::panic::Location::caller();}",
            "#[cfg(test)] fn g(){ let _=std::panic::Location::caller; }",
            "fn g(){let _=line!();}",
            "fn g(){let _=file!();}",
            "#[track_caller] fn g(){}",
            "macro_rules! c{($n:ident)=>{fn g(){let $n=0;let _=std::panic::Location::$n();}}}c!(caller);",
        ] {
            let error = run(&format!("{local}{other}")).unwrap_err();
            assert!(format!("{error:#}").contains("location-dependent"), "{other}: {error:#}");
        }
        Ok(())
    }

    #[test]
    fn cargo_outputs_round_trip() -> Result<()> {
        fixture(false)
    }

    #[test]
    #[ignore = "requires staged Rattle and Bazel"]
    fn rattle_build_script_test() -> Result<()> {
        fixture(true)
    }

    fn fixture(rattle: bool) -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let repo = tmp.path();
        fs::create_dir(repo.join("src"))?;
        fs::write(
            repo.join("Cargo.toml"),
            r#"
[package]
name="script-example"
edition="2024"
version="0.1.0"
[features]
fast=[]
"#,
        )?;
        fs::write(
            repo.join("build.rs"),
            r##"
fn main(){
    let out=std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(out.join("code.rs"),"pub const ANSWER:u8=42;").unwrap();
    std::fs::write(out.join("api.rs"),"#[doc(hidden)] pub mod api { pub use crate::ANSWER; }").unwrap();
    std::fs::write(out.join("text"),"x\"y\n").unwrap();
    println!("cargo::rustc-env=MODE=demo");
    println!("cargo::rustc-check-cfg=cfg(enabled)");
    println!("cargo::rustc-check-cfg=cfg(size, values(\"large\"))");
    if cfg!(feature="fast"){
        println!("cargo::rustc-cfg=enabled");
        println!("cargo::rustc-cfg=size=\"large\"");
    }
}
"##,
        )?;
        let source = r#"
include!(concat!(env!("OUT_DIR"), "/code.rs"));
macro_rules! declarations {
    () => {
        include!(concat!(env!("OUT_DIR"), "/api.rs"));
    };
}
declarations!();
#[cfg_attr(enabled, cfg(size="large"))]
pub const NOTE:&str=include_str!(concat!(env!("OUT_DIR"), "/text"));
#[cfg(all(enabled,not(any()),size = "large"))]
pub fn answer()->u8{api::ANSWER}
pub const ACTIVE:bool=cfg!(enabled);
pub const MODE:&str=env!("MODE");
pub const VERSION:&str=env!("CARGO_PKG_VERSION");
#[cfg(target_feature="sse2")]
pub const SIMD:bool=true;
#[cfg(not(target_feature="sse2"))]
pub const SIMD:bool=false;
pub const RAW:&str="cfg!(enabled)";
#[test]
fn script_values(){
    assert_eq!(answer(),42);
    assert!(ACTIVE);
    assert_eq!(NOTE,"x\"y\n");
    assert_eq!(MODE,"demo");
    assert_eq!(VERSION,"0.1.0");
    assert!(SIMD);
}
"#;
        fs::write(repo.join("src/lib.rs"), source)?;
        assert!(Command::new("cargo").current_dir(repo).arg("generate-lockfile").status()?.success());
        let flags = ["--features=fast".into(), "--target-dir=target".into()];
        let roots = ["script-example".into()];
        for test in [false, true] {
            let mut graph = graph::load(repo, &roots, test, &flags)?;
            assert!(graph[&roots[0]].blockers.contains(PENDING));
            collect(repo, &mut graph, &roots, test, &flags)?;
            let p = &graph[&roots[0]];
            assert!(p.blockers.is_empty(), "{:?}", p.blockers);
            assert_eq!(p.script.as_ref().unwrap().env["MODE"], "demo");
            let mut reference = Command::new("rustc");
            crate::resolve::configure_cargo(&mut reference, p);
            let env = reference.get_envs().collect::<BTreeMap<_, _>>();
            assert_eq!(env[std::ffi::OsStr::new("CARGO_MANIFEST_DIR")], Some(repo.as_os_str()));
            assert_eq!(env[std::ffi::OsStr::new("MODE")], Some(std::ffi::OsStr::new("demo")));
            if rattle {
                let (root, toolchain) = crate::staging::workspace()?;
                let resolver = crate::resolve::Resolver::new(&graph)?;
                let (label, _) = crate::emit::generate(&root, &roots[0], p, &BTreeMap::new(), &resolver)?;
                if test {
                    ensure!(
                        Command::new("bazel")
                            .current_dir(root)
                            .args(["test", "--jobs=3", &format!("{label}:check")])
                            .status()?
                            .success(),
                        "Bazel test failed"
                    );
                } else {
                    let labels = BTreeMap::from([(roots[0].clone(), label)]);
                    crate::probe::run(&root, &toolchain, &graph, &roots, &labels, repo)?;
                }
                continue;
            }
            let stage_dir = tempfile::tempdir()?;
            let dst = stage_dir.path().join("lib.rs");
            fs::write(&dst, source)?;
            let edits = stage(stage_dir.path(), p, "script_example", &crate::resolve::Resolver::new(&graph)?)?;
            assert_eq!(edits.len(), 4);
            assert!(edits.iter().any(|e| e["macro"] == "declarations" && e["generated"] == "api.rs"));
            let generated = fs::read_to_string(&dst)?;
            assert!(generated.contains("cfg_attr(all(), cfg(all()))"));
            assert!(generated.contains("ACTIVE:bool=cfg!(all())"));
            assert!(generated.contains("#[cfg(all())]\npub const SIMD:bool=true;"));
            assert!(generated.contains("#[cfg(not(all()))]"));
            assert!(generated.contains(r#""cfg!(enabled)""#));
            assert!(!generated.contains("OUT_DIR"));
            fs::write(
                &dst,
                format!(
                    "{generated}\nfn main(){{assert_eq!(answer(),42);assert!(ACTIVE);assert_eq!(NOTE,{:?});assert_eq!(MODE,\"demo\");}}",
                    "x\"y\n"
                ),
            )?;
            let bin = stage_dir.path().join("test");
            assert!(
                Command::new("rustc")
                    .envs(crate::emit::crate_env(stage_dir.path(), p)?)
                    .arg(&dst)
                    .arg("-o")
                    .arg(&bin)
                    .status()?
                    .success()
            );
            assert!(Command::new(bin).status()?.success());
        }
        Ok(())
    }
    #[test]
    fn cfg_placeholders_and_nested_files() -> Result<()> {
        let dynamic =
            r#"macro_rules! dynamic { ($($f:literal),*) => { #[cfg(all($(target_feature=$f,)*))] fn run(){} } }"#;
        let target = Keys::from([("target_feature".into(), Some("sse2".into()))]);
        let mut defs = templates::Definitions { source: dynamic, changed: &mut vec![] };
        assert!(scan(dynamic.parse().unwrap(), &target, &mut vec![], &mut vec![], Some(&mut defs)).is_err());
        let mut text = String::from(r#"macro_rules! wrap { (#[cfg($p:meta)])=>{} } #[cfg(enabled)] fn f(){}"#);
        let mut edits = vec![];
        scan(text.parse().unwrap(), &Keys::from([("enabled".into(), None)]), &mut edits, &mut vec![], None)?;
        replace(&mut text, edits);
        assert_eq!(text, "macro_rules! wrap { (#[cfg($p:meta)])=>{} } #[cfg(all())] fn f(){}");
        assert!(location_dependent(r#"include_bytes!(concat!(env!("OUT_DIR"),"/lib.so"))"#.parse().unwrap(), true));
        assert!(!location_dependent(r#"const S:&str="include!";"#.parse().unwrap(), true));
        Ok(())
    }

    #[test]
    fn reject_unreported_link_args_and_escaping_paths() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let out = root.join("out");
        fs::create_dir(&out)?;
        fs::create_dir(root.join("run"))?;
        let msg = json!({"linked_libs":[],"linked_paths":[],"out_dir":out,"cfgs":[],"env":[]});
        fs::write(root.join("run/stdout"), "cargo::rustc-link-arg=-s")?;
        assert!(Output::read(&msg).unwrap_err().to_string().contains("rustc-link-arg"));
        fs::write(root.join("run/stdout"), "")?;
        let s = Output::read(&msg)?;
        for code in [
            "pub const L:u32 = line!();",
            "pub const C:u32 = r#column!();",
            "pub const F:&str = file!();",
            "#[track_caller] pub fn f(){}",
            "use std::line as here; pub const L:u32 = here!();",
        ] {
            fs::write(out.join("generated.rs"), code)?;
            let text = String::from(r#"include!(concat!(env!("OUT_DIR"),"/generated.rs"));"#);
            let error = generated::validate(&text, &s).unwrap_err();
            assert!(error.to_string().contains("location-dependent"), "{error}");
        }
        fs::write(root.join("secret"), "hidden")?;
        std::os::unix::fs::symlink(root.join("secret"), out.join("escape"))?;
        for tail in ["/../secret", "/escape", "/missing"] {
            let text = format!(r#"const S:&str=include_str!(concat!(env!("OUT_DIR"), "{tail}"));"#);
            assert!(generated::validate(&text, &s).is_err());
        }
        Ok(())
    }
}
