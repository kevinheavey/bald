use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const CLIENT: &str = include_str!("../../fixtures/reach/raw_views/lib.rs");
const HANDLES: &str = include_str!("../../fixtures/reach/raw_views/handles.rs");

fn package(root: &Path, client: &str, handles: &str) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), client)?;
    fs::write(src.join("handles.rs"), handles)?;
    Ok(Package { src, test: true, edition: "2024".into(), ..Default::default() })
}

#[test]
fn callback_and_raw_views_keep_a_rust_reference_for_deref() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let source =
        [CLIENT, include_str!("../../fixtures/reach/callbacks.rs"), include_str!("../../fixtures/reach/dyn_deref.rs")]
            .join("\n");
    let p = package(root, &source, HANDLES)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(root, "combined", &p, &BTreeMap::new(), &r)?;
    let stage = root.join(label.trim_start_matches("//"));
    let reference = stage.join("rust-reference/src");
    let hash = emit::hash(&reference)?;
    assert_eq!(hash, emit::hash(&p.src)?);
    for rule in ["raw pointer views", "callback tables"] {
        assert!(changes.iter().any(|v| v["rule"] == rule), "{rule}");
    }
    let views = changes.iter().filter(|v| v["rule"] == "dyn dereference").collect::<Vec<_>>();
    assert_eq!(views.len(), 2);
    assert!(views.iter().all(|v| v["rust_reference_sha256"] == hash));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, source);
    assert!(stage.join("src/handles.rt").exists() && !stage.join("src/handles.rs").exists());
    assert!(fs::read_to_string(stage.join("src/lib.rs"))?.contains("DerefUnsizedMut"));
    assert!(fs::read_to_string(reference.join("lib.rs"))?.contains("impl DerefMut for Owner"));
    let exe = root.join("reference");
    ensure!(
        Command::new("rustc")
            .args(["--edition=2024", "--test"])
            .arg(reference.join("lib.rs"))
            .arg("-o")
            .arg(&exe)
            .status()?
            .success(),
        "mixed Rust reference did not compile"
    );
    let output = Command::new(exe).output()?;
    ensure!(
        output.status.success() && String::from_utf8_lossy(&output.stdout).contains("3 passed"),
        "mixed Rust reference did not exercise all inputs: {output:?}"
    );
    Ok(())
}

#[test]
fn validate_pointer_semantics() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let p = package(root, CLIENT, HANDLES)?;
    let pass = stage(&p.src, "probe", &p, &r)?;
    let callback = root.join("specs");
    fs::create_dir(&callback)?;
    fs::write(callback.join("Lib.antt"), include_str!("../callbacks/Lib.antt"))?;
    let edit = pass.publish(&p.src, "probe", &BTreeMap::new())?;
    assert_eq!(edit["sized_private_constructors"], 1);
    assert_eq!(edit["raw_constructions"], 1);
    assert_eq!(edit["view_uses"], 5);
    let helper = fs::read_to_string(p.src.join("__rattle_raw.rt"))?;
    assert!(helper.contains("use crate::handles::Lens as Source;"));
    assert!(helper.contains("source.inner.cast()"));
    assert!(helper.contains("fn load(self)"));
    assert!(helper.contains("fn exclusive(self)"));
    assert!(helper.contains("fn update(self)"));
    let thin = fs::read_to_string(p.src.join("handles.rt"))?;
    assert!(thin.contains("where W: ::core::marker::Sized"));
    assert!(thin.contains("shared_word Self-mir lifetime-b W-name self-mir model"));
    assert!(thin.contains("borrowed_word Self-mir lifetime-a V-name self-mir model"));
    let proof = fs::read_to_string(root.join("proofs/RawFunctions.antt"))?;
    assert!(proof.contains("handles-impl-Lens-b-W-load-by_hand"));
    assert!(proof.contains("handles-impl-Change-a-V-update-by_hand"));
    assert!(proof.contains("g.W-lives g.W.name"));
    assert!(proof.contains("g.V-lives g.V.name"));
    let index = fs::read_to_string(callback.join("Lib.antt"))?;
    assert!(index.starts_with("pub mod RawView\npub use Rattle.probe.specs.RawView as raw_view\n"));
    assert!(index.ends_with(include_str!("../callbacks/Lib.antt")));
    assert_eq!(
        fill("REFNAME(REFNAME) REFNAME_suffix", &[("REFNAME", "MUTNAME"), ("MUTNAME", "y")]),
        "MUTNAME(MUTNAME) REFNAME_suffix"
    );

    let reject = |client: &str, module: &str, why: &str| -> Result<()> {
        let temp = tempfile::tempdir()?;
        let p = package(temp.path(), client, module)?;
        let err = stage(&p.src, "probe", &p, &r).err().context("accepted unsupported pointer use")?;
        ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
        Ok(())
    };
    reject(&CLIENT.replace("mod handles;", "pub mod handles;"), HANDLES, "reachable pointer wrapper")?;
    reject(CLIENT, &HANDLES.replace("*self\n", "core::hint::black_box(*self)\n"), "custom Clone behavior")?;
    reject(
        CLIENT,
        &HANDLES.replace("&*self.inner.as_ptr()", "&*self.inner.as_ptr().wrapping_byte_add(1)"),
        "must only expose",
    )?;
    reject(CLIENT, &HANDLES.replace("unsafe { &mut", "core::hint::black_box(1); unsafe { &mut"), "must only expose")?;
    reject(
        CLIENT,
        &HANDLES.replace("inner: self.inner", "inner: core::hint::black_box(self.inner)"),
        "must preserve the pointer",
    )?;
    reject(
        CLIENT,
        &format!(
            "{HANDLES} impl<'a,T:?Sized> AsRef<NonNull<T>> for Lens<'a,T> {{fn as_ref(&self)->&NonNull<T>{{&self.inner}}}}"
        ),
        "unsupported trait",
    )?;
    reject(
        &format!("{CLIENT} fn extra(slice:&[u8]){{let _ = Lens::borrow(slice);}}"),
        HANDLES,
        "requires unsized support",
    )?;
    reject(
        &format!("{CLIENT} fn extra(n:&Number){{drop(unsafe{{erase(n as *const Number as *mut Number)}});}}"),
        HANDLES,
        "unsupported dynamic pointer",
    )?;
    for bypass in [
        r#"fn direct<'a>(p:NonNull<dyn crate::Access>) -> Lens<'a, dyn crate::Access> {
                Lens { inner:p, lease:PhantomData }
            }"#,
        r#"fn foreign(f:extern "C" fn()->Lens<'static,dyn crate::Access>) -> Lens<'static,dyn crate::Access> {
                f()
            }"#,
        r#"struct Other(Lens<'static,dyn crate::Access>);
            fn project(o:Other) -> Lens<'static,dyn crate::Access> { o.0 }"#,
        r#"fn extract(f:Option<Lens<'static,dyn crate::Access>>) -> Lens<'static,dyn crate::Access> {
                f.unwrap()
            }"#,
    ] {
        reject(CLIENT, &format!("{HANDLES}\n{bypass}"), "unrecognized construction")?;
    }
    reject(
        &format!(
            "{CLIENT} #[cfg(test)] fn extra(n:&Number)-> &dyn Access {{unsafe{{erase(n as *const Number as *mut Number).load()}}}}"
        ),
        HANDLES,
        "differ in test mode",
    )?;
    reject(&format!("{CLIENT} mod __rattle_raw {{}}"), HANDLES, "helper collision")?;
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn verify_pointer_views() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let p = package(temp.path(), CLIENT, HANDLES)?;
    let file = p.src.join("lib.rs");
    let exe = temp.path().join("original");
    ensure!(
        Command::new("rustc")
            .args(["--edition=2024", "--test", "-O"])
            .arg(&file)
            .arg("-o")
            .arg(&exe)
            .status()?
            .success(),
        "original view test compile"
    );
    ensure!(Command::new(exe).status()?.success(), "original pointer test");
    let (root, _) = crate::staging::workspace()?;
    let (label, edits) = emit::generate(&root, "raw_fixture", &p, &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|e| e["rule"] == "raw pointer views").context("missing pointer translation")?;
    assert_eq!(edit["raw_constructions"], 1);
    assert_eq!(fs::read_to_string(&file)?, CLIENT);
    assert_eq!(fs::read_to_string(p.src.join("handles.rs"))?, HANDLES);
    // No caller obligations are erased. In particular, the unannotated
    // erase method accepts null and the reads have no borrow witnesses.
    let verdict = Command::new("bazel")
        .current_dir(&root)
        .args(["test", "--jobs=2", "--keep_going", &format!("{label}:check")])
        .output()?;
    let log = String::from_utf8_lossy(&verdict.stderr);
    let errors = log.lines().filter(|line| line.starts_with("error:")).collect::<Vec<_>>();
    let rejected = ["erase", "read", "edit", "round_trip"].map(|name| format!("error: `{name}` has goals"));
    ensure!(
        !verdict.status.success()
            && rejected.iter().all(|s| errors.iter().any(|line| line.starts_with(s)))
            && errors
                .iter()
                .all(|line| line.contains("makes or follows a raw pointer")
                    || rejected.iter().any(|s| line.starts_with(s)))
            && log.contains("new_unchecked-requires"),
        "expected proof failures confined to the original callers of {label}: {log}"
    );
    println!("rejected missing caller permissions {label}");

    // Exercise the very same generated files in a separate, fully checked
    // Rattle client. Its code and proofs aren't shipped with the translation.
    let generated = root.join(label.trim_start_matches("//"));
    let temp = tempfile::Builder::new().prefix("view_").tempdir_in(&root)?;
    let checked = temp.path();
    fs::create_dir(checked.join("src"))?;
    fs::create_dir(checked.join("proofs"))?;
    for name in ["BUILD.bazel", "src/handles.rt", "proofs/RawFunctions.antt", "proofs/RawLaws.antt"] {
        fs::copy(generated.join(name), checked.join(name))?;
    }
    emit::copy(&generated.join("specs"), &checked.join("specs"))?;
    let index = checked.join("specs/Lib.antt");
    fs::write(
        &index,
        fs::read_to_string(&index)? + "pub from Rattle.core.specs.Objects.Object use RefHides, MutHides\n",
    )?;
    let raw = "src/__rattle_raw.rt";
    fs::write(
        checked.join(raw),
        fs::read_to_string(generated.join(raw))? + "\n" + include_str!("../../audit/raw_views/bridge.rt"),
    )?;
    fs::write(checked.join("src/lib.rt"), include_str!("../../audit/raw_views/client.rt"))?;
    fs::write(checked.join("proofs/Client.antt"), include_str!("../../audit/raw_views/Client.antt"))?;
    crate::contracts::index(checked, "raw_fixture")?;
    let name = checked.file_name().unwrap().to_str().unwrap();
    ensure!(
        Command::new("bazel")
            .current_dir(&root)
            .args(["test", "--jobs=2", "--test_output=all", &format!("//{name}:check")])
            .status()?
            .success(),
        "verified Rattle view test"
    );
    let log = fs::read_to_string(root.join("bazel-testlogs").join(name).join("check/test.log"))?;
    ensure!(log.contains("raw_fixture::round_trip") && log.contains("1 passed, 0 failed"), "missing view test: {log}");
    Ok(())
}
