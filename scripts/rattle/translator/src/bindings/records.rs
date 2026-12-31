//! Exercise generated C declarations with the locked GNU/Linux libc source.
use super::*;
use std::process::Command;

const CLIENT: &str = include_str!("../../fixtures/reach/system_records.rs");
const ENTRY: &str = "fn main() { system_records::run(); }\n";

pub(super) fn control(tmp: &Path, system: &Package, client: &str) -> Result<PathBuf> {
    let mut build = Command::new("rustc");
    crate::resolve::configure_cargo(&mut build, system);
    let rust = |cmd: &mut Command| -> Result<()> {
        ensure!(
            cmd.current_dir(tmp).args(["-O", "--target", crate::graph::TARGET]).status()?.success(),
            "rustc failed"
        );
        Ok(())
    };
    rust(
        build
            .args(["--crate-name", "libc", "--edition", &system.edition, "--crate-type=rlib"])
            .arg(system.src.join("lib.rs")),
    )?;
    fs::write(tmp.join("system_records.rs"), client)?;
    rust(Command::new("rustc").args([
        "--edition=2024",
        "--crate-type=rlib",
        "--extern",
        "libc=liblibc.rlib",
        "system_records.rs",
    ]))?;
    fs::write(tmp.join("control.rs"), ENTRY)?;
    rust(Command::new("rustc").args([
        "--edition=2024",
        "--extern",
        "system_records=libsystem_records.rlib",
        "-L",
        "dependency=.",
        "control.rs",
    ]))?;
    Ok(tmp.join("control"))
}

fn run(tmp: &Path, program: &Path) -> Result<Vec<u8>> {
    let input = tmp.join("input");
    let output = tmp.join("out");
    fs::write(&input, b"a\0b\xffZalpha\x80\r\n12345\0\xfe")?;
    let status = Command::new(program).stdin(fs::File::open(input)?).stdout(fs::File::create(&output)?).output()?;
    ensure!(status.status.success() && status.stderr.is_empty() && status.stdout.is_empty(), "{program:?} {status:?}");
    let mut expected = b"alpha\x80\r\na\0b\xffZ12345".to_vec();
    expected.resize(32, 0);
    expected.extend_from_slice(b"12345\0\xfepha\x80\r\n");
    let actual = fs::read(&output)?;
    ensure!(
        actual.len() == expected.len() + 65536 * 32 && actual.starts_with(&expected),
        "wrong output or missing wait results from {program:?}"
    );
    for (status, expected) in [
        (0, [0, 0, 0, 0, 0, 1, 0, 0]),
        (0x137f, [1, 19, 0, 0, 127, 0, 19, 0]),
        (0xffff, [0, 255, 1, 0, 127, 0, 255, 1]),
    ] {
        let start = 45 + status * 32;
        let results =
            actual[start..start + 32].as_chunks::<4>().0.iter().copied().map(i32::from_le_bytes).collect::<Vec<_>>();
        ensure!(results == expected, "incorrect wait status {status}: {results:?}");
    }
    Ok(actual)
}

pub(super) fn locked_libc() -> Result<Package> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).context("missing repo")?;
    let release = vec!["--release".to_owned()];
    let roots = vec!["bald-memory-advice".to_owned()];
    let mut packages = crate::graph::load(repo, &roots, false, &release)?;
    let scripts = crate::script::collect(repo, &mut packages, &roots, false, &release)?;
    ensure!(scripts["successful"] == true, "build script capture failed");
    let system = packages.remove("libc").context("missing libc")?;
    ensure!(system.external && system.deps.is_empty() && system.blockers.is_empty(), "unexpected libc graph");
    Ok(system)
}

pub(super) fn case(tmp: &Path, system: Package, client: &str) -> Result<Graph> {
    let src = tmp.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), client)?;
    let sample = Package {
        src,
        deps: BTreeSet::from(["libc".to_owned()]),
        profile: system.profile.clone(),
        target_env: system.target_env.clone(),
        target_features: system.target_features.clone(),
        edition: "2024".into(),
        ..Default::default()
    };
    let name = "system_records";
    let graph = Graph::from([(name.into(), sample), ("libc".into(), system)]);
    Ok(graph)
}

pub(super) fn build(root: &Path, label: &str) -> Result<(tempfile::TempDir, PathBuf)> {
    let stage = tempfile::Builder::new().prefix("record_").tempdir_in(root)?;
    let package = stage.path().file_name().unwrap().to_str().unwrap();
    fs::create_dir(stage.path().join("src"))?;
    fs::write(stage.path().join("src/main.rs"), ENTRY)?;
    fs::write(
        stage.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(name="client", crate_edition="2024", const_eval=True, proved=False, fallback=False, debug_assertions=False,
    o3=True, rust_deps=[], deps=["//library/std","{label}"])
"#
        ),
    )?;
    let status =
        Command::new("bazel").current_dir(root).args(["build", "--jobs=1", &format!("//{package}:client")]).status()?;
    let image = root.join("bazel-bin").join(package).join("client");
    ensure!(
        status.success() && image.with_extension("unproved").is_file() && !image.with_extension("verdict").exists(),
        "expected unproved native client"
    );
    Ok((stage, image))
}

#[test]
#[ignore = "locked Bald graph, Rattle and Bazel on x86-64 Linux"]
fn real_gather_scatter_and_system_name() -> Result<()> {
    let system = locked_libc()?;
    let temp = tempfile::tempdir()?;
    let tmp = temp.path();
    let rust = control(tmp, &system, CLIENT)?;
    let expected = run(tmp, &rust)?;
    let graph = case(tmp, system, CLIENT)?;
    let name = "system_records";
    let (root, tools) = crate::staging::workspace()?;
    let resolver = Resolver::new(&graph)?;
    let projection =
        project(&root, &graph, &crate::graph::order(&graph), &resolver, "libc")?.context("missing libc projection")?;
    ensure!(projection.allowed.contains(name), "{:?}", projection.refused);
    let declarations = &projection.report["bindings"]["declarations"];
    for kind in [
        "utsname",
        "iovec",
        "uname",
        "readv",
        "writev",
        "pwritev",
        "strtol",
        "group",
        "getgrgid_r",
        "getgrgid",
        "sigset_t",
        "sigemptyset",
        "sigismember",
        "sigaddset",
        "sigdelset",
        "rusage",
        "timeval",
        "getrusage",
        "fstat",
        "stat",
        "fd_set",
        "select",
        "posix_spawnattr_t",
        "posix_spawnattr_init",
        "posix_spawnattr_getflags",
        "posix_spawnattr_setflags",
        "posix_spawnattr_destroy",
        "fstatfs64",
        "statfs64",
        "type::statfs64",
        "type::sysinfo",
        "sysinfo",
        "getpid",
        "siginfo_t",
        "waitid",
        "open_how",
    ] {
        ensure!(declarations[kind].is_object(), "missing declaration of {kind}");
    }
    assert_eq!(
        declarations["group"]["layout"]["fields"][3],
        json!({"field":"gr_mem","type":"*mut *mut i8","offset":24})
    );
    assert!(declarations["getgrgid_r"]["item"].as_str().unwrap().contains("v4: *mut *mut crate::group"));
    assert!(declarations["getgrgid"]["item"].as_str().unwrap().contains(" -> *mut crate::group"));
    assert_eq!(declarations["sigset_t"]["layout"]["private_fields"], json!(["__val"]));
    assert_eq!(
        declarations["rusage"]["layout"]["fields"][1],
        json!({"field":"ru_stime","type":"crate::timeval","offset":16})
    );
    assert_eq!(declarations["stat"]["layout"]["maybe_uninit_fields"], json!(["__pad0", "__unused"]));
    assert_eq!(declarations["stat"]["layout"]["size"], 144);
    assert_eq!(declarations["fd_set"]["layout"]["fields"][0]["type"], "[u64; 16]");
    assert_eq!(declarations["posix_spawnattr_t"]["layout"]["maybe_uninit_fields"], json!(["__pad"]));
    assert_eq!(declarations["posix_spawnattr_t"]["layout"]["size"], 336);
    assert_eq!(declarations["Padding"]["private_wrapper"], true);
    assert_eq!(declarations["type::sysinfo"]["layout"]["size"], 112);
    assert_eq!(
        declarations["type::sysinfo"]["layout"]["fields"][13],
        json!({"field":"_f","type":"[i8; 0]","offset":108})
    );
    assert!(declarations["sysinfo"]["item"].as_str().unwrap().contains("fn sysinfo(v0: *mut crate::sysinfo)"));
    assert_eq!(declarations["siginfo_t"]["layout"]["alignment"], 8);
    assert_eq!(
        declarations["siginfo_t"]["layout"]["fields"][4],
        json!({"field":"_align","type":"[u64; 0]","offset":128})
    );
    assert_eq!(declarations["open_how"]["layout"]["non_exhaustive"], true);
    assert_eq!(declarations["timeval"]["layout"]["size"], 16);
    assert_eq!(declarations["utsname"]["layout"]["size"], 390);
    assert_eq!(declarations["iovec"]["layout"]["fields"][1]["offset"], 8);
    assert_eq!(declarations["type::statfs64"]["layout"]["size"], 120);
    assert_eq!(projection.stage, PARTIAL);
    for function in
        ["WIFSTOPPED", "WSTOPSIG", "WIFCONTINUED", "WIFSIGNALED", "WTERMSIG", "WIFEXITED", "WEXITSTATUS", "WCOREDUMP"]
    {
        let entry = &declarations[function];
        assert!(entry["symbol"].is_null());
        assert!(entry["inline"]["runtime_mir"].is_string() && entry["inline"]["ctfe_mir"].is_string());
        assert_eq!(entry["inline"]["abi"], "C");
        assert!(entry["item"].as_str().unwrap().contains("pub const extern \"C\" fn"));
    }
    for (prefix, record, field) in [("FD", "fd_set", "fds_bits"), ("CPU", "cpu_set_t", "bits")] {
        assert_eq!(declarations[record]["layout"]["fields"][0]["type"], "[u64; 16]");
        for op in ["CLR", "ISSET", "SET", "ZERO"] {
            let entry = &declarations[format!("{prefix}_{op}")];
            let proof = &entry["inline"];
            assert!(entry["symbol"].is_null() && proof["runtime_mir"].is_string() && proof.get("ctfe_mir").is_none());
            assert_eq!(proof["record"], record);
            assert_eq!(proof["field"], field);
            assert_eq!(proof["argument"], usize::from(op != "ZERO"));
            assert_eq!(proof["unsafe"], true);
            assert_eq!(proof["abi"], "C");
            assert!(entry["item"].as_str().unwrap().contains("pub unsafe extern \"C\" fn"));
        }
    }
    assert_eq!(projection.indirect, BTreeSet::from([name.to_owned()]));
    let calls = &projection.report["bindings"]["consumers"][name]["private_calls"];
    assert_eq!(
        calls["library"],
        json!({
            "BY_FD":{"symbol":"fstatfs64","calls":2},
            "BY_PATH":{"symbol":"statfs64","calls":1}
        })
    );
    assert_eq!(calls["library"], calls["test"]);
    let labels = BTreeMap::from([("libc".into(), projection.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), projection)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, _) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &resolver, inputs, &mut vec![])?;
    let (_stage, image) = build(&root, &label)?;
    for _ in 0..2 {
        let output = run(tmp, &image)?;
        if let Some(i) = output.iter().zip(&expected).position(|(a, b)| a != b) {
            bail!(
                "system result differs at byte {i}, status {}, field {}",
                i.saturating_sub(45) / 32,
                i.saturating_sub(45) % 32 / 4
            );
        }
    }
    ensure!(run(tmp, &rust)? == expected, "unstable Rust reference");
    let mut generated = labels.clone();
    generated.insert(name.into(), label.clone());
    bindings["libc"].verify(&root, &graph, &generated, &BTreeMap::new(), &resolver, "libc")?;

    reject_clients(
        &root,
        &tools,
        &graph,
        &labels,
        &[
            (
                "pub fn make()->libc::open_how{libc::open_how{flags:0,mode:0,resolve:0}}",
                "private fields, or may gain more",
            ),
            ("pub fn read(p:&libc::stat){let _=p.__pad0;}", "private"),
        ],
    )
}

// Check the dialect consumer on the real projected provider too.
// Use a fresh directory so no published client is ever mutated.
pub(super) fn reject_clients(
    root: &Path,
    tools: &Path,
    graph: &Graph,
    labels: &BTreeMap<String, String>,
    cases: &[(&str, &str)],
) -> Result<()> {
    let name = "system_records";
    let negative = tempfile::Builder::new().prefix("record_visibility_").tempdir_in(root)?;
    let bad = negative.path();
    fs::create_dir(bad.join("src"))?;
    let mut probes = labels.clone();
    probes.insert(name.into(), format!("//{}", bad.file_name().unwrap().to_str().unwrap()));
    for &(body, reason) in cases {
        let report = tempfile::tempdir()?;
        fs::write(bad.join("src/lib.rs"), body)?;
        let err =
            crate::probe::run(root, tools, graph, &crate::graph::order(graph), &probes, report.path()).unwrap_err();
        assert!(format!("{err:#}").contains("some probes failed"), "{err:#}");
        let verdict: Value = serde_json::from_slice(&fs::read(report.path().join("probes.json"))?)?;
        assert_eq!(verdict["libc"]["stage"], PARTIAL);
        assert_eq!(verdict[name]["stage"], "mir", "{verdict}");
        assert!(
            verdict[name]["diagnostic"]
                .as_array()
                .unwrap()
                .iter()
                .any(|line| line.as_str().is_some_and(|s| s.contains(reason))),
            "{verdict}"
        );
    }
    Ok(())
}
