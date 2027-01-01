//! Compare repeated executions in separate empty working directories.
//! Drivers are trusted programs. Working directories are not sandboxes.
#[cfg(test)]
pub(crate) mod fixture;

use crate::{emit, graph::Package, reports::digest, save_json};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fs,
    os::unix::{fs::PermissionsExt, process::ExitStatusExt},
    path::Path,
    process::Command,
};

// Test fixtures only. A known theorem failure must stay visible, and no
// runtime target can replace the strict one or enter a production report.
#[cfg(test)]
pub(crate) fn unproved_fixture(
    root: &Path,
    label: &str,
    original: &Path,
    driver: &Path,
    expected: &[&str],
) -> Result<()> {
    unproved_dependency(root, label, label, original, driver, expected)
}

// Keep the failed strict target and the exact dependency that raised the
// theorem obligations distinct when a client brings in a support library.
#[cfg(test)]
pub(crate) fn unproved_dependency(
    root: &Path,
    label: &str,
    checked: &str,
    original: &Path,
    driver: &Path,
    expected: &[&str],
) -> Result<()> {
    let checked_name = checked.rsplit('/').next().context("missing checked crate")?;
    let name = label.rsplit('/').next().context("missing crate")?;
    let check = Command::new("bazel").args(["build", "--jobs=1", label]).current_dir(root).output()?;
    let log = String::from_utf8_lossy(&check.stderr);
    let errors = log.lines().filter(|s| s.starts_with("error:")).collect::<Vec<_>>();
    ensure!(
        !check.status.success()
            && !expected.is_empty()
            && errors == expected
            && log.contains(&format!("Checking the theorem of {checked}:{checked_name} failed: (Exit 1):"))
            && log.contains("executing RattleTheorem command")
            && log
                .lines()
                .filter(|s| s.starts_with("ERROR:") && !s.contains("Build did NOT complete successfully"))
                .count()
                == 1,
        "expected only the known library theorem failure: {log}"
    );
    let rust = tempfile::tempdir()?;
    let lib = rust.path().join(format!("lib{name}.rlib"));
    let binary = rust.path().join("baseline");
    let compile = |file: &Path, extra: &[&str], dest: &Path| -> Result<()> {
        let status =
            Command::new("rustc").args(["--edition=2024", "-O"]).args(extra).arg(file).arg("-o").arg(dest).status()?;
        ensure!(status.success(), "failed to build original fixture");
        Ok(())
    };
    compile(original, &["--crate-type=lib", "--crate-name", name], &lib)?;
    compile(driver, &["--extern", &format!("{name}={}", lib.display())], &binary)?;
    let trial = tempfile::Builder::new().prefix("unproved_").tempdir_in(root)?;
    let package = trial.path().file_name().unwrap().to_str().unwrap();
    fs::create_dir(trial.path().join("src"))?;
    fs::copy(driver, trial.path().join("src/main.rs"))?;
    fs::write(
        trial.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(name="client", crate_edition="2024", const_eval=True, proved=False, fallback=False, debug_assertions=False, o3=True, deps=["//library/std","{label}"])
"#
        ),
    )?;
    let status =
        Command::new("bazel").args(["build", "--jobs=1", &format!("//{package}:client")]).current_dir(root).status()?;
    let path = root.join("bazel-bin").join(package).join("client");
    ensure!(
        status.success() && path.with_extension("unproved").is_file() && !path.with_extension("verdict").exists(),
        "missing unproved client"
    );
    exercise(
        &binary,
        &path,
        0,
        None,
        &mut json!({"verdict":false,"library_failure":expected}),
        &rust.path().join("results.json"),
    )
}

fn stream(bytes: &[u8]) -> Value {
    let hash = Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect::<String>();
    json!({"bytes":bytes.len(),"sha256":hash,"newlines":bytes.iter().filter(|&&b|b==b'\n').count()})
}
fn files(base: &Path, dir: &Path, out: &mut Value) -> Result<()> {
    for item in fs::read_dir(dir)? {
        let item = item?;
        let ty = item.file_type()?;
        let path = item.path();
        let name = path.strip_prefix(base)?.to_str().context("non-UTF8 output path")?;
        ensure!(ty.is_file() || ty.is_dir(), "unsupported output entry {name}");
        let mode = item.metadata()?.permissions().mode() & 0o7777;
        if ty.is_dir() {
            out[name] = json!({"directory":true,"mode":mode});
            files(base, &path, out)?;
        } else {
            out[name] = json!({"sha256":digest(&path)?,"mode":mode,"bytes":item.metadata()?.len()});
        }
    }
    Ok(())
}
struct Observation {
    report: Value,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}
fn observe(bin: &Path, input: Option<&Path>) -> Result<Observation> {
    let cwd = tempfile::tempdir()?;
    let mut command = Command::new(bin.canonicalize()?);
    if let Some(input) = input {
        command.stdin(fs::File::open(input)?);
    }
    let result = command.current_dir(cwd.path()).output()?;
    let mut outputs = json!({});
    files(cwd.path(), cwd.path(), &mut outputs)?;
    Ok(Observation {
        report: json!({"exit":result.status.code(),"signal":result.status.signal(),"stdout":stream(&result.stdout),"stderr":stream(&result.stderr),"outputs":outputs}),
        stdout: result.stdout,
        stderr: result.stderr,
    })
}
fn exercise(
    rust: &Path,
    rattle: &Path,
    expected: u8,
    input: Option<&Path>,
    report: &mut Value,
    path: &Path,
) -> Result<()> {
    report["runs"] = json!({"rust":[],"rattle":[]});
    let mut first: Option<Observation> = None;
    let mut difference = None;
    for (side, exe) in [("rust", rust), ("rattle", rattle), ("rattle", rattle), ("rust", rust)] {
        let observed = observe(exe, input)?;
        report["runs"][side].as_array_mut().unwrap().push(observed.report.clone());
        save_json(path, report)?;
        if let Some(reference) = &first {
            for (stream, a, b) in
                [("stdout", &reference.stdout, &observed.stdout), ("stderr", &reference.stderr, &observed.stderr)]
            {
                if a != b && difference.is_none() {
                    let offset = a.iter().zip(b).take_while(|(x, y)| x == y).count();
                    difference = Some(format!("{side} {stream} differs from first Rust run at byte {offset}"));
                }
            }
        } else {
            first = Some(observed);
        }
    }
    let check = validate(&report["runs"], expected).and_then(|_| {
        if let Some(message) = &difference {
            anyhow::bail!("{message}");
        }
        Ok(())
    });
    report["matched"] = json!(check.is_ok());
    if let Err(error) = &check {
        report["difference"] = json!(error.to_string());
    }
    if let Some(message) = difference {
        report["first_stream_difference"] = json!(message);
    }
    save_json(path, report)?;
    check
}
fn validate(runs: &Value, expected: u8) -> Result<()> {
    let reference = &runs["rust"][0];
    for key in ["exit", "signal", "stdout", "stderr", "outputs"] {
        for side in ["rust", "rattle"] {
            ensure!(runs[side][0][key] == runs[side][1][key], "{side} {key} changed between runs");
        }
        ensure!(reference[key] == runs["rattle"][0][key], "Rust and Rattle differ in {key}");
    }
    ensure!(
        reference["exit"] == expected,
        "expected exit {expected}, got {} (signal {})",
        reference["exit"],
        reference["signal"]
    );
    ensure!(
        expected != 0
            || reference["stdout"]["bytes"] != 0
            || reference["stderr"]["bytes"] != 0
            || reference["outputs"] != json!({}),
        "no observable output"
    );
    Ok(())
}

fn build(cmd: &mut Command, report: &mut Value, path: &Path) -> Result<()> {
    let argv = std::iter::once(cmd.get_program())
        .chain(cmd.get_args())
        .map(|a| a.to_str().context("non-UTF8 build command"))
        .collect::<Result<Vec<_>>>()?;
    let cwd = cmd.get_current_dir().map(Path::to_path_buf).unwrap_or(std::env::current_dir()?);
    report["commands"].as_array_mut().unwrap().push(json!({"argv":argv,"cwd":cwd}));
    save_json(path, report)?;
    ensure!(cmd.status()?.success(), "build failed for {}", cmd.get_program().to_string_lossy());
    Ok(())
}
#[derive(Default)]
pub struct Options {
    pub expected_exit: Option<u8>,
    pub stdin: Option<std::path::PathBuf>,
    pub application: Option<std::path::PathBuf>,
    pub application_subset: Option<Value>,
    pub client_widths: Option<Value>,
}

type Unit<'a> = (String, &'a Package, &'a str);
// Cargo caps lints on registry code (warn under -vv). A registry
// library with deny(warnings) can otherwise fail on the host before
// the original client gets a chance to run. Keep diagnostics visible.
fn sources(root: &Path, units: &[Unit<'_>]) -> Result<(Value, BTreeSet<String>)> {
    let mut foreign = BTreeSet::new();
    let mut map = json!({});
    for (id, p, label) in units {
        ensure!(map.get(id).is_none(), "duplicate comparison unit {id}");
        let staged = root.join(label.trim_start_matches("//")).join("src");
        map[id] = json!({"package_id":p.package_id,"features":p.features,"label":label,
             "original_sha256":emit::hash(&p.src)?,"staged_sha256":emit::hash(&staged)?});
        if p.registry_dependency() {
            map[id]["reference_lint_cap"] = json!("warn");
        }
        for dep in crate::support::libraries(root, staged.parent().unwrap())? {
            if dep.boundary == crate::support::Boundary::Foreign {
                foreign.insert(id.to_owned());
            }
            map[id][dep.field] = json!(dep.label);
        }
    }
    Ok((map, foreign))
}

// A dependency may be the only unit that instantiates a measured owner.
// Use one adapter for the complete reference graph, including the driver.
pub(crate) fn reference_compiler(temp: &Path, observe: bool) -> Result<impl Fn() -> Command + '_> {
    let adapter = if observe {
        let wrapper = temp.join("observe");
        crate::reach::build_wrapper(&wrapper)?;
        let output = Command::new("rustc").args(["--print", "sysroot"]).output()?;
        ensure!(output.status.success(), "missing Rust sysroot");
        fs::write(temp.join("observe-cells"), "")?;
        Some((wrapper, String::from_utf8(output.stdout)?))
    } else {
        None
    };
    Ok(move || {
        let Some((wrapper, sysroot)) = &adapter else { return Command::new("rustc") };
        let mut cmd = Command::new(wrapper);
        cmd.env("REACH_DIR", temp).args(["rustc", "--sysroot", sysroot.trim()]);
        cmd
    })
}

fn reference_library(
    mut reference: Command,
    temp: &Path,
    search: &str,
    name: &str,
    unit: &Package,
    resolver: &crate::resolve::Resolver<'_>,
) -> Result<Command> {
    crate::resolve::configure_cargo(&mut reference, unit);
    if unit.registry_dependency() {
        reference.arg("--cap-lints=warn");
    }
    resolver.host_tools(&mut reference, unit, true)?;
    reference.args([
        "--target",
        crate::graph::TARGET,
        "--edition",
        &unit.edition,
        "-O",
        "--crate-name",
        name,
        "--crate-type=rlib",
        "-L",
        search,
    ]);
    for dep in &unit.deps {
        let key = crate::graph::ident(dep);
        let rlib = temp.join(format!("lib{key}.rlib"));
        ensure!(rlib.is_file(), "missing comparison dependency {dep}");
        reference.arg("--extern").arg(format!("{}={}", unit.extern_name(dep), rlib.display()));
    }

    reference.arg(unit.src.join("lib.rs")).arg("-o").arg(temp.join(format!("lib{name}.rlib")));
    Ok(reference)
}

pub fn run_units(
    root: &Path,
    units: &[Unit<'_>],
    driver: &Path,
    options: Options,
    output: &Path,
    resolver: &crate::resolve::Resolver<'_>,
) -> Result<()> {
    let (_, p, label) = units.last().context("missing comparison target")?;
    let expected = options.expected_exit.unwrap_or(0);
    let temp = tempfile::tempdir()?;
    let bin = temp.path().join("reference");
    let path = output.join("comparison.json");
    let version = Command::new("bazel").current_dir(root).arg("--version").output()?;
    ensure!(version.status.success(), "cannot determine Bazel version");
    let staged = root.join(label.trim_start_matches("//")).join("src");
    let mut report = json!({
        "matched":false,"commands":[],"expected_exit":expected,
        "bazel":String::from_utf8(version.stdout)?.trim(),
        "library":label,"original_sha256":emit::hash(&p.src)?,"staged_sha256":emit::hash(&staged)?,
        "driver_sha256":digest(driver)?,"driver":driver,"package_id":p.package_id,
        "profile":p.profile,"features":p.features,"target":crate::graph::TARGET
    });
    let (libraries, foreign) = sources(root, units)?;
    report["units"] = libraries.clone();
    if let Some(run) = &options.application {
        report["application_capture"] = json!(run);
    }
    if let Some(subset) = &options.application_subset {
        ensure!(
            options.application.is_some() && report["driver_sha256"] == subset["driver_sha256"],
            "client changed after selecting application inputs"
        );
        report["application_subset"] = subset.clone();
    }
    if let Some(evidence) = options.client_widths {
        ensure!(
            options.application.is_some() && evidence["driver_sha256"] == report["driver_sha256"],
            "client changed after specializing constant widths"
        );
        report["client_widths"] = evidence;
    }
    for (name, unit, label) in units {
        if !crate::script::archive::dependencies(unit).is_empty()
            || root.join(label.trim_start_matches("//")).join("native.json").try_exists()?
            || root.join(label.trim_start_matches("//")).join(crate::bindings::MANIFEST).try_exists()?
            || foreign.contains(name)
        {
            report["blocked"] =
                json!({"unit":name,"reason":"native input requires an explicit ABI and contract review"});
            crate::save_json(&path, &report)?;
            anyhow::bail!("native input for {name} requires an explicit ABI and contract review");
        }
    }
    let stdin = if let Some(source) = options.stdin {
        ensure!(source.is_file(), "expected a regular input file");
        let copy = temp.path().join("stdin");
        let sha = digest(&source)?;
        fs::copy(&source, &copy)?;
        ensure!(digest(&copy)? == sha, "input changed during copy");
        report["stdin"] = json!({"source":source,"sha256":sha});
        Some(copy)
    } else {
        None
    };
    // Rebuild original sources in dependency order. The generated tree
    // is only an input to the Rattle build, including for indirect deps.
    let search = format!("dependency={}", temp.path().display());
    let layouts = units
        .iter()
        .filter(|(_, p, _)| !p.cell_layouts.is_empty())
        .map(|(id, p, _)| (id.as_str(), &p.cell_layouts))
        .collect::<std::collections::BTreeMap<_, _>>();
    let compiler = reference_compiler(temp.path(), !layouts.is_empty())?;
    for (name, unit, _) in units {
        let mut library = reference_library(compiler(), temp.path(), &search, name, unit, resolver)?;
        build(&mut library, &mut report, &path)?;
    }
    let mut reference = compiler();
    reference.args([
        "--target",
        crate::graph::TARGET,
        "--edition=2024",
        "--crate-name",
        "driver_compare",
        "-O",
        "-L",
        &search,
    ]);
    // Ordinary clients see a single selected root. A closed-application
    // experiment may use all the units covered by the same capture.
    let linked = if options.application.is_some() { units } else { &units[units.len() - 1..] };
    let externs = linked
        .iter()
        .map(|(key, _, _)| format!("{key}={}", temp.path().join(format!("lib{key}.rlib")).display()))
        .collect::<Vec<_>>();
    for (_, dependency, _) in linked {
        resolver.host_tools(&mut reference, dependency, false)?;
    }
    for arg in &externs {
        reference.arg("--extern").arg(arg);
    }
    build(reference.arg(driver).arg("-o").arg(&bin), &mut report, &path)?;
    if !layouts.is_empty() {
        let names = units.iter().map(|(name, _, _)| name.as_str()).chain(["driver_compare"]);
        crate::reach::validate_units(temp.path(), names)?;
        report["cell_layouts"] = crate::cell_union::check_client(temp.path(), &layouts)?;
        save_json(&path, &report)?;
    }
    let stage = tempfile::tempdir_in(root)?;
    fs::create_dir(stage.path().join("src"))?;
    fs::copy(driver, stage.path().join("src/main.rs"))?;
    ensure!(report["driver_sha256"] == digest(&stage.path().join("src/main.rs"))?, "driver changed during comparison");
    let src = stage.path().join("src");
    let inspect = || resolver.client_storage(&externs, &search, &src.join("main.rs"));
    let changes = crate::storage::rewrite(&src, &inspect()?)?;
    if !changes.is_empty() {
        crate::script::check_locations(&src)?;
        ensure!(!inspect()?.lines().any(|l| l.starts_with("typed_static\t")), "remaining static in client");
        report["storage"] = json!(changes);
        save_json(&path, &report)?;
    }
    let labels = linked.iter().map(|(key, _, label)| (key.as_str(), *label)).collect::<Vec<_>>();
    let crate::forward::ClientReports { dispatch, selection, packed, slice_output, records } =
        crate::forward::client(root, &labels, &externs, &search, &src, resolver)?;
    if let Some(notes) = packed {
        report["packed"] = notes;
        save_json(&path, &report)?;
    }
    if let Some(notes) = slice_output {
        report["slice_output"] = notes;
        save_json(&path, &report)?;
    }
    if let Some(notes) = records {
        report["records"] = notes;
        save_json(&path, &report)?;
    }
    if let Some(notes) = selection {
        report["boolean"] = notes;
        save_json(&path, &report)?;
    }
    if let Some(notes) = dispatch {
        report["dispatch"] = notes;
        save_json(&path, &report)?;
    }
    let deps = linked.iter().map(|(_, _, label)| format!("\"{label}\"")).collect::<Vec<_>>().join(", ");
    fs::write(
        stage.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(name = "driver_compare", const_eval = True, deps = ["//library/std", {deps}], o3 = True, debug_assertions = False, crate_edition = "2024")
"#
        ),
    )?;
    let target = emit::publish(root, "driver_compare", stage)?;
    report["client_label"] = json!(target);
    build(Command::new("bazel").current_dir(root).args(["build", "--jobs=3", &target]), &mut report, &path)?;
    ensure!(
        (libraries, foreign) == sources(root, units)? && report["driver_sha256"] == digest(driver)?,
        "library changed during comparison"
    );
    let translated = root.join("bazel-bin").join(target.trim_start_matches("//")).join("driver_compare");
    report["executables"] =
        json!({"rust":{"path":bin,"sha256":digest(&bin)?},"rattle":{"path":translated,"sha256":digest(&translated)?}});
    exercise(&bin, &translated, expected, stdin.as_deref(), &mut report, &path)?;
    println!(
        "Matched {} stdout lines, {} stderr lines, {} output entries and exit {expected} twice. Report {}",
        report["runs"]["rust"][0]["stdout"]["newlines"],
        report["runs"]["rust"][0]["stderr"]["newlines"],
        report["runs"]["rust"][0]["outputs"].as_object().unwrap().len(),
        path.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reference_lint_cap_only_applies_to_registry_dependencies() {
        let mut p = Package {
            external: true,
            package_id: "registry+https://example.invalid#test@0.1.0".into(),
            ..Default::default()
        };
        assert!(p.registry_dependency());
        p.external = false;
        assert!(!p.registry_dependency());
        p.external = true;
        p.package_id = "path+file:///work/source#0.1.0".into();
        assert!(!p.registry_dependency());
    }
    #[test]
    fn check_every_observation_and_expected_failure() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let driver = |name: &str, body: &str| -> Result<_> {
            let bin = temp.path().join(name);
            fs::write(&bin, format!("#!/bin/sh\nset -eu\n{body}\n"))?;
            fs::set_permissions(&bin, fs::Permissions::from_mode(0o700))?;
            Ok(bin)
        };
        let code = "mkdir sub; printf abc >sub/result; printf out; printf err >&2; exit 17";
        let reference = driver("reference", code)?;
        let path = temp.path().join("result.json");
        let run = |other: &Path, exit: u8| exercise(&reference, other, exit, None, &mut json!({}), &path);
        let echo = driver("echo-input", "cat")?;
        let input = temp.path().join("data");
        fs::write(&input, b"abc\0def")?;
        let mut report = json!({});
        exercise(&echo, &echo, 0, Some(&input), &mut report, &path)?;
        assert_eq!(report["runs"]["rattle"][1]["stdout"], stream(b"abc\0def"));
        assert!(exercise(&echo, &driver("truncate", "head -c 3")?, 0, Some(&input), &mut report, &path).is_err());
        run(&reference, 17)?;
        let data: Value = serde_json::from_slice(&fs::read(&path)?)?;
        assert_eq!(data["runs"]["rust"][1]["outputs"]["sub/result"]["bytes"], 3);
        assert_eq!(data["matched"], true);
        assert!(run(&reference, 0).is_err());
        for (replace, with, key) in
            [("abc", "xyz", "outputs"), ("err", "ERR", "stderr"), ("out", "OUT", "stdout"), ("17", "18", "exit")]
        {
            let other = driver("other", &code.replace(replace, with))?;
            assert!(run(&other, 17).unwrap_err().to_string().contains(key));
            let data: Value = serde_json::from_slice(&fs::read(&path)?)?;
            assert_eq!(data["matched"], false);
        }
        let unstable = driver("vary", &code.replace("printf out", "printf %s \"$PWD\""))?;
        assert!(run(&unstable, 17).unwrap_err().to_string().contains("between runs"));
        let link = driver("link", "ln -s nowhere link")?;
        assert!(observe(&link, None).is_err());
        let silent = driver("silent", "exit 0")?;
        assert!(exercise(&silent, &silent, 0, None, &mut json!({}), &path).is_err());
        Ok(())
    }
}
