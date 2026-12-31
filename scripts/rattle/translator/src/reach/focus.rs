//! Verify the surface used by a small executable and, optionally, an upstream
//! integration test. Unlike reach, this does not claim coverage of the linker.
use super::{Cut, build_wrapper, location, overlay};
use crate::{
    emit,
    graph::{self, Package, ident},
    reports::digest,
    resolve, save_json, script,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use syn::{Item, UseTree, spanned::Spanned};

const DRIVER: &str = "driver_compare";
const SUITE: &str = "focus_tests";

struct Client {
    name: &'static str,
    file: PathBuf,
    sha: String,
}
impl Client {
    fn new(name: &'static str, file: &Path) -> Result<Self> {
        let file = file.canonicalize()?;
        let sha = digest(&file)?;
        Ok(Self { name, file, sha })
    }
}

struct Experiment<'a> {
    wrapper: PathBuf,
    rustc: PathBuf,
    id: &'a str,
    pkg: &'a Package,
    clients: Vec<Client>,
}
impl Experiment<'_> {
    fn compile(&self, dir: &Path, cuts: &[Cut]) -> Result<()> {
        fs::create_dir_all(dir)?;
        fs::write(dir.join(format!("{}.watch", self.id)), "")?;
        overlay(dir, cuts)?;
        let command = || {
            let mut cmd = Command::new(&self.wrapper);
            cmd.env("REACH_DIR", dir)
                .arg(&self.rustc)
                .args(["--target", graph::TARGET, "--out-dir"])
                .arg(dir)
                .args(["-O", "--cap-lints=allow"]);
            cmd
        };
        let mut lib = command();
        resolve::configure_cargo(&mut lib, self.pkg);
        checked(
            lib.args(["--crate-name", self.id, "--crate-type=rlib", "--edition", &self.pkg.edition])
                .arg(self.pkg.src.join("lib.rs")),
        )?;
        for c in &self.clients {
            let mut cmd = command();
            if c.name == SUITE {
                cmd.args(["--test", "--edition", &self.pkg.edition]);
                resolve::configure_cargo(&mut cmd, self.pkg);
            } else {
                cmd.arg("--edition=2024");
            }
            checked(
                cmd.args(["--crate-name", c.name, "--emit=mir,link", "--extern"])
                    .arg(format!("{}={}/lib{}.rlib", self.id, dir.display(), self.id))
                    .arg(&c.file),
            )?;
        }
        Ok(())
    }

    fn validate(&self, before: &Path, after: &Path, files: &BTreeSet<PathBuf>) -> Result<Value> {
        let hooks = format!("{}.obligations", self.id);
        let protected = digest(&before.join(&hooks))?;
        ensure!(protected == digest(&after.join(&hooks))?, "expanded hooks or compile-time checks changed");
        let mut clients = json!({});
        for c in &self.clients {
            let mut hashes = json!({});
            for ext in ["reach", "mir"] {
                let file = format!("{}.{ext}", c.name);
                let hash = digest(&before.join(&file))?;
                ensure!(hash == digest(&after.join(&file))?, "{file} changed");
                hashes[ext] = json!(hash);
            }
            ensure!(digest(&c.file)? == c.sha, "client changed while checking");
            clients[c.name] = json!({"source":c.file,"sha256":c.sha,"unchanged":hashes});
        }
        let name = format!("{}.reach", self.id);
        let before = fs::read_to_string(before.join(&name))?;
        let after = fs::read_to_string(after.join(&name))?;
        let mut retained = Vec::new();
        let mut instances = BTreeSet::new();
        let mut removed = 0;
        for line in before.lines() {
            let mut fields = line.split('\t');
            match fields.next() {
                Some("M") => {
                    instances.insert(line);
                }
                Some("D" | "R")
                    if fields.next().and_then(location).is_some_and(|(file, _)| files.contains(Path::new(file))) =>
                {
                    removed += 1;
                }
                Some("D" | "R" | "U") => retained.push(line),
                _ => anyhow::bail!("unrecognized compiler record"),
            }
        }
        // Generic instantiations emitted solely for an omitted library body
        // can disappear. Nothing may appear, and clients must match in full.
        let mut expected = retained.iter();
        let mut kept = 0;
        for line in after.lines() {
            if line.starts_with("M\t") {
                ensure!(instances.contains(line), "new library instance");
                kept += 1;
            } else {
                ensure!(expected.next().copied() == Some(line), "retained library binding changed");
            }
        }
        ensure!(expected.next().is_none(), "missing retained library binding");
        Ok(
            json!({"clients":clients,"expanded_obligations_sha256":protected,"omitted_body_and_reference_records":removed,
            "retained_library_records":retained.len(),"original_library_instances":instances.len(),
            "retained_library_instances":kept}),
        )
    }
}

fn checked(cmd: &mut Command) -> Result<()> {
    let out = cmd.output()?;
    ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    Ok(())
}

// A module can also supply a global hook, a compile-time check or code
// outside its namespace. Don't infer that these are dead from missing calls.
fn protected(tokens: proc_macro2::TokenStream) -> bool {
    use proc_macro2::TokenTree as T;
    use syn::ext::IdentExt;
    let mut it = tokens.into_iter().peekable();
    while let Some(token) = it.next() {
        match token {
            T::Group(g) if protected(g.stream()) => return true,
            T::Ident(i)
                if matches!(
                    i.unraw().to_string().as_str(),
                    "no_mangle"
                        | "export_name"
                        | "used"
                        | "link_section"
                        | "link"
                        | "global_allocator"
                        | "panic_handler"
                        | "alloc_error_handler"
                        | "global_asm"
                        | "macro_export"
                        | "include"
                ) =>
            {
                return true;
            }
            // Match the declaration, never the inferred pointee in *const _.
            T::Ident(i)
                if i == "const"
                    && matches!(it.peek(),Some(T::Ident(n)) if n=="_")
                    && matches!(it.clone().nth(1),Some(T::Punct(c)) if c.as_char()==':') =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

struct Module {
    name: String,
    files: BTreeSet<PathBuf>,
    cuts: Vec<Cut>,
}

fn plain_attrs(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|a| ["doc", "cfg", "allow", "deprecated"].iter().any(|name| a.path().is_ident(name)))
}

fn use_of(tree: &UseTree, name: &syn::Ident, root: bool) -> bool {
    let UseTree::Path(p) = tree else { return false };
    if p.ident == *name {
        return true;
    }
    if p.ident == "self" || root && p.ident == "crate" {
        return matches!(&*p.tree,UseTree::Path(path) if path.ident==*name);
    }
    false
}

// Only direct out-of-line declarations in lib.rs and mod.rs. Find their
// sibling re-exports as part of the same edit. Never guess a renamed path.
fn candidates(src: &Path, lib_trace: &str) -> Result<Vec<Module>> {
    let active = lib_trace
        .lines()
        .filter_map(|row| row.strip_prefix("D\t")?.split('\t').next().and_then(location).map(|(p, _)| PathBuf::from(p)))
        .collect::<BTreeSet<_>>();
    let mut all = vec![];
    crate::specialize::files(src, &mut all)?;
    all.sort();
    let mut choices = vec![];
    for file in &all {
        let root = file == &src.join("lib.rs");
        if !root && !file.ends_with("mod.rs") {
            continue;
        }
        let dir = file.parent().unwrap();
        let source = fs::read_to_string(file)?;
        let parsed = syn::parse_file(&source)?;
        for item in parsed.items.iter().rev() {
            let Item::Mod(m) = item else { continue };
            if m.content.is_some() || m.unsafety.is_some() {
                continue;
            }
            // A cfg_attr(path=...) is safe to nominate only when the
            // compiler actually observed definitions at the default path.
            if !m.attrs.iter().all(|a| plain_attrs(std::slice::from_ref(a)) || a.path().is_ident("cfg_attr")) {
                continue;
            }
            let base = dir.join(m.ident.to_string());
            let flat = base.with_extension("rs");
            let nested = base.join("mod.rs");
            if flat.exists() == nested.exists() {
                continue;
            }
            let files = all.iter().filter(|p| **p == flat || p.starts_with(&base)).cloned().collect::<BTreeSet<_>>();
            if active.is_disjoint(&files)
                || m.attrs.iter().any(|a| a.path().is_ident("cfg_attr"))
                    && !active.contains(&flat)
                    && !active.contains(&nested)
            {
                continue;
            }
            if files.iter().any(|p| fs::read_to_string(p).ok().and_then(|s| s.parse().ok()).is_none_or(protected)) {
                continue;
            }
            let cut = |range| Cut { path: file.clone(), range, owners: vec![], reason: "client module" };
            let mut cuts = vec![cut(m.span().byte_range())];
            for other in &parsed.items {
                if let Item::Use(u) = other
                    && u.leading_colon.is_none()
                    && plain_attrs(&u.attrs)
                    && use_of(&u.tree, &m.ident, root)
                {
                    cuts.push(cut(u.span().byte_range()));
                }
            }
            choices.push(Module { name: base.strip_prefix(src)?.to_string_lossy().into(), files, cuts });
        }
    }
    // Try parents before children. Revisit dependencies after their callers.
    choices.sort_by_key(|m| m.cuts[0].path.components().count());
    Ok(choices)
}

fn project(exp: &Experiment<'_>, original: &Path, stage: &Path, report: &mut Value) -> Result<Package> {
    let src = &exp.pkg.src;
    let trace = fs::read_to_string(original.join(format!("{}.reach", exp.id)))?;
    let mut choices = candidates(src, &trace)?;
    let mut cuts = vec![];
    let mut omitted = BTreeSet::new();
    let mut verdicts = BTreeMap::new();
    let mut rejected = BTreeMap::new();
    loop {
        let start = cuts.len();
        let mut retry = vec![];
        for mut m in choices {
            if omitted.contains(&m.cuts[0].path) {
                rejected.remove(&m.name);
                continue;
            }
            let trial = tempfile::tempdir()?;
            let keep = cuts.len();
            cuts.append(&mut m.cuts);
            let files = omitted.union(&m.files).cloned().collect::<BTreeSet<_>>();
            let change = exp.compile(trial.path(), &cuts).and_then(|_| exp.validate(original, trial.path(), &files));
            match change {
                Ok(_) => {
                    let paths = m.files.iter().map(|p| p.strip_prefix(src)).collect::<Result<Vec<_>, _>>()?;
                    verdicts.insert(m.name.clone(), json!(paths));
                    rejected.remove(&m.name);
                    omitted = files;
                }
                Err(e) => {
                    m.cuts = cuts.split_off(keep);
                    rejected.insert(m.name.clone(), format!("{e:#}").lines().take(4).collect::<Vec<_>>().join("\n"));
                    retry.push(m);
                }
            }
        }
        if cuts.len() == start || retry.is_empty() {
            break;
        }
        choices = retry;
    }
    let complete = tempfile::tempdir()?;
    exp.compile(complete.path(), &cuts)?;
    report["comparison"] = exp.validate(original, complete.path(), &omitted)?;
    if exp.clients.iter().any(|client| client.name == SUITE) {
        let reduced = native_tests(complete.path())?;
        ensure!(report["native_tests"] == json!(reduced), "reduced native test inventory changed");
        report["reduced_native_tests"] = json!(reduced);
    }
    report["omitted_modules"] = json!(verdicts);
    report["retained_candidates"] = json!(rejected);
    let projected = crate::resources::snapshot(exp.pkg, stage)?;
    for cut in &cuts {
        let path = complete.path().join("overlay").join(cut.path.canonicalize()?.strip_prefix("/")?);
        fs::copy(path, projected.src.join(cut.path.strip_prefix(src)?))?;
    }
    // Keep all other files unchanged, including unselected cfg alternatives.
    // The module declarations, not a filesystem deletion, control the build.
    Ok(projected)
}

fn native_tests(original: &Path) -> Result<BTreeSet<String>> {
    let bin = original.join(SUITE);
    let out = Command::new(bin).current_dir(original).args(["--test-threads=1", "--format=pretty"]).output()?;
    let log = String::from_utf8(out.stdout)?;
    ensure!(out.status.success(), "native tests failed: {log}\n{}", String::from_utf8_lossy(&out.stderr));
    let mut tests = BTreeSet::new();
    for line in log.lines().filter_map(|l| l.strip_prefix("test ")) {
        if line.starts_with("result:") {
            continue;
        }
        let name = line.strip_suffix(" ... ok").context("expected only ordinary passing Rust tests")?;
        ensure!(tests.insert(name.into()), "duplicate test name");
    }
    ensure!(
        !tests.is_empty() && log.contains(&format!("test result: ok. {} passed; 0 failed; 0 ignored;", tests.len())),
        "missing tests or unsupported Rust test output"
    );
    Ok(tests)
}

fn test_names(log: &str) -> Result<BTreeSet<String>> {
    let mut tests = BTreeSet::new();
    let mut summary = false;
    for line in log.lines().filter(|s| !s.trim().is_empty()) {
        ensure!(!summary, "trailing Rattle test output");
        if line == format!("{} passed, 0 failed", tests.len()) {
            summary = true;
            continue;
        }
        let mut words = line.split_whitespace();
        if words.next() != Some("ok") {
            ensure!(
                tests.is_empty() && !line.contains("focus_tests::") && !line.contains(" passed, "),
                "unexpected Rattle test output: {line}"
            );
            continue;
        }
        let name = words.next().and_then(|s| s.strip_prefix("focus_tests::")).context("unexpected Rattle test name")?;
        ensure!(
            !name.is_empty() && words.next().is_none() && tests.insert(name.into()),
            "invalid or duplicate Rattle test"
        );
    }
    ensure!(!tests.is_empty() && summary, "no complete Rattle test summary");
    Ok(tests)
}

fn suite(root: &Path, p: &Package, label: &str, client: &Client, expected: &BTreeSet<String>) -> Result<Value> {
    let stage = tempfile::tempdir_in(root)?;
    fs::create_dir(stage.path().join("src"))?;
    let input = stage.path().join("src/lib.rs");
    fs::copy(&client.file, &input)?;
    ensure!(digest(&input)? == client.sha, "test source changed");
    let debug = p.profile["debug_assertions"].as_bool().context("missing Cargo debug setting")?;
    let debug = if debug { "True" } else { "False" };
    fs::write(
        stage.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl", "rattle_library", "rattle_test")
rattle_library(
    name = "{SUITE}",
    deps = ["//library/std", "{label}"],
    const_eval = True,
    crate_edition = "{}",
    debug_assertions = {debug},
    crate_features = {},
)
rattle_test(name = "check", crate = ":{SUITE}")
"#,
            p.edition,
            json!(p.features)
        ),
    )?;
    let library = emit::publish(root, SUITE, stage)?;
    let test = format!("{library}:check");
    ensure!(
        Command::new("bazel")
            .current_dir(root)
            .args(["test", "--jobs=2", "--test_output=errors", &test])
            .status()?
            .success(),
        "Rattle integration suite failed"
    );
    let log = root.join("bazel-testlogs").join(library.trim_start_matches("//")).join("check/test.log");
    let actual = test_names(&fs::read_to_string(&log)?)?;
    ensure!(
        &actual == expected,
        "test inventory changed: {:?}",
        actual.symmetric_difference(expected).collect::<Vec<_>>()
    );
    Ok(json!({"label":test,"matched":actual,"log_sha256":digest(&log)?}))
}

pub(crate) fn run(package: &str, driver: &Path, test: Option<&str>, flags: &[String], output: &Path) -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = [package.to_owned()];
    let mut graph = graph::load(repo, &roots, false, flags)?;
    script::collect(repo, &mut graph, &roots, false, flags)?;
    let id = ident(package);
    let name = if graph.get(package).is_some_and(|p| !p.src.as_os_str().is_empty()) { package } else { &id };
    let pkg = graph.get(name).context("no matching library")?;
    ensure!(
        pkg.blockers.is_empty() && pkg.deps.is_empty(),
        "focus requires a standalone library: {:?} {:?}",
        pkg.blockers,
        pkg.deps
    );
    ensure!(id != DRIVER && id != SUITE, "conflicting client name");
    let mut clients = vec![Client::new(DRIVER, driver)?];
    if let Some(name) = test {
        ensure!(!name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'), "invalid test name");
        clients.push(Client::new(SUITE, &pkg.src.parent().unwrap().join("tests").join(format!("{name}.rs")))?);
    }
    let source_hash = emit::hash(&pkg.src)?;
    script::check_locations(&pkg.src)?;
    let temp = tempfile::tempdir()?;
    let original = temp.path().join("original");
    let stage = temp.path().join("src");
    let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output()?;
    ensure!(sysroot.status.success(), "no Rust sysroot");
    let rustc = Path::new(String::from_utf8(sysroot.stdout)?.trim()).join("bin/rustc");
    let exp = Experiment { wrapper: temp.path().join("compiler"), rustc, id: &id, pkg, clients };
    build_wrapper(&exp.wrapper)?;
    exp.compile(&original, &[])?;
    let path = output.join("report.json");
    let mut report = json!({"scope":"specified clients only","package_id":pkg.package_id,"features":pkg.features,
        "profile":pkg.profile,"target":graph::TARGET,"original_sha256":source_hash,
        "build_script":pkg.script.as_ref().map(script::Output::report),"validated":false});
    if test.is_some() {
        report["native_tests"] = json!(native_tests(&original)?);
    }
    save_json(&path, &report)?;
    let projected = project(&exp, &original, &stage, &mut report)?;
    ensure!(source_hash == emit::hash(&pkg.src)?, "library changed during projection");
    report["validated"] = json!(true);
    save_json(&path, &report)?;
    let (root, _) = crate::staging::workspace()?;
    let clients = exp.clients;
    let original_pkg = graph[name].clone();
    *graph.get_mut(name).unwrap() = projected;
    let resolver = resolve::Resolver::new(&graph)?;
    let (label, changes) = emit::generate(&root, name, &graph[name], &BTreeMap::new(), &resolver)?;
    report["label"] = json!(label);
    report["transformations"] = json!(changes);
    save_json(&path, &report)?;
    println!("Projected library {label}");
    let pkg = &original_pkg;
    if let Some(client) = clients.get(1) {
        report["rattle_tests"] =
            suite(&root, pkg, &label, client, &serde_json::from_value(report["native_tests"].clone())?)?;
        save_json(&path, &report)?;
    }
    ensure!(
        source_hash == emit::hash(&pkg.src)? && digest(driver)? == clients[0].sha,
        "input changed before comparison"
    );
    crate::compare::run_units(&root, &[(id, pkg, &label)], driver, Default::default(), output, &resolver)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skip_hooks_and_assertions() {
        for text in [
            "const _: () = assert!(guard());",
            "macro_rules! register { () => {#[unsafe(link_section=\".init_array\")] static A:u8=1;}}",
            "#[cfg_attr(unix,unsafe(no_mangle))] fn entry(){}",
            "#[macro_export] macro_rules! make { () => {} }",
            "core::arch::global_asm!(\"nop\");",
        ] {
            assert!(protected(text.parse().unwrap()), "{text}");
        }
        assert!(!protected("fn f(p:*mut u32){let _: *const u32=p as *const _;}".parse().unwrap()));
    }

    #[test]
    fn check_complete_suite() {
        let seen =
            test_names("ok      focus_tests::first\nok      focus_tests::inside::other\n2 passed, 0 failed\n").unwrap();
        assert_eq!(seen, BTreeSet::from(["first".into(), "inside::other".into()]));
        for log in [
            "",
            "0 passed, 0 failed",
            "ok focus_tests::first\n2 passed, 0 failed",
            "ok focus_tests::first\nok focus_tests::first\n2 passed, 0 failed",
            "ok unrelated::first\n1 passed, 0 failed",
            "ok focus_tests::first\n1 passed, 1 failed",
            "ignored focus_tests::absent\nok focus_tests::first\n1 passed, 0 failed",
            "ok focus_tests::first\n1 passed, 0 failed\n1 passed, 0 failed",
            "ok focus_tests::first\n1 passed, 0 failed\nignored focus_tests::absent",
        ] {
            assert!(test_names(log).is_err(), "{log}");
        }
    }

    #[test]
    fn recheck_rejects_a_new_binding_even_when_the_output_is_identical() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path();
        let src = dir.join("lib");
        fs::create_dir(&src)?;
        fs::write(
            src.join("lib.rs"),
            r#"
pub struct Key;
pub trait Read { fn read(&self) -> u32; }
impl Read for Key { fn read(&self)->u32 { 7 } }
mod preferred;
mod dead;
pub use dead::not_needed;
mod checked;
macro_rules! register { () => { #[used] static KEEP: u32 = 1; } }
macro_rules! check { () => { const _: () = assert!(2 > 1); } }
mod effect;
mod invariant;
"#,
        )?;
        fs::write(src.join("preferred.rs"), "impl crate::Key { pub fn read(&self)->u32{7} }")?;
        fs::write(src.join("dead.rs"), "pub fn not_needed()->u32{3}")?;
        fs::write(src.join("checked.rs"), "const _: () = assert!(1==1); pub fn check(){}")?;
        fs::write(src.join("effect.rs"), "register!();")?;
        fs::write(src.join("invariant.rs"), "check!();")?;
        let driver = dir.join("driver.rs");
        fs::write(&driver, "use key::Read;fn main(){println!(\"{}\",key::Key.read());}")?;
        let pkg = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
        let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output()?;
        let exp = Experiment {
            wrapper: dir.join("wrapper"),
            rustc: Path::new(String::from_utf8(sysroot.stdout)?.trim()).join("bin/rustc"),
            id: "key",
            pkg: &pkg,
            clients: vec![Client::new(DRIVER, &driver)?],
        };
        build_wrapper(&exp.wrapper)?;
        let original = dir.join("original");
        exp.compile(&original, &[])?;
        let mut report = json!({});
        let stage = dir.join("stage");
        project(&exp, &original, &stage, &mut report)?;
        assert_eq!(report["omitted_modules"], json!({"dead":["dead.rs"]}), "{report}");
        assert!(report["retained_candidates"]["preferred"].as_str().unwrap().contains("changed"), "{report}");
        for name in ["effect", "invariant"] {
            assert!(report["retained_candidates"][name].as_str().unwrap().contains("expanded hooks"), "{report}");
        }
        let result = fs::read_to_string(stage.join("lib.rs"))?;
        assert!(result.contains("mod checked;") && result.contains("mod preferred;"));
        assert!(!result.contains("mod dead;") && !result.contains("not_needed"));
        assert!(fs::read_to_string(src.join("lib.rs"))?.contains("mod dead;"));
        Ok(())
    }
}
