use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const SOURCE: &str = include_str!("../../fixtures/slice_params/lib.rs");
const DRIVER: &str = include_str!("../../fixtures/slice_params/main.rs");

fn setup(base: &Path, input: &str) -> Result<Graph> {
    let src = base.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), input)?;
    let p = Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    Ok(Graph::from([("span_args".into(), p)]))
}

#[test]
#[ignore = "used by audit/box_slice.py with staged Rattle and Bazel"]
fn stage_arguments() -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = setup(d.path(), SOURCE)?;
    let (root, toolchain) = crate::staging::workspace()?;
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(&root, "span_args", &g["span_args"], &BTreeMap::new(), &r)?;
    assert_eq!(changes.iter().filter(|e| e["rule"] == "private raw slice parameter").count(), 1);
    crate::probe::run(
        &root,
        &toolchain,
        &g,
        &["span_args".into()],
        &BTreeMap::from([("span_args".into(), label.clone())]),
        d.path(),
    )?;
    println!("span_args evidence {} {label}", digest_bytes(SOURCE.as_bytes()));
    Ok(())
}

#[test]
fn preserve_pointers_and_counts_in_private_calls() -> Result<()> {
    for explicit in [true, false] {
        let d = tempfile::tempdir()?;
        let source = if explicit { SOURCE.into() } else { SOURCE.replace("(&*input)", "(*input)") };
        let g = setup(d.path(), &source)?;
        let r = Resolver::new(&g)?;
        let (label, reports) = emit::generate(d.path(), "span_args", &g["span_args"], &BTreeMap::new(), &r)?;
        let report = reports.iter().find(|e| e["rule"] == "private raw slice parameter").unwrap();
        assert_eq!(report["sites"].as_array().unwrap().len(), 8);
        let path = d.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        let code = fs::read_to_string(path)?;
        assert!(code.contains("crate::__take_slice(input)") && code.contains("crate::__read_len(input)"));
        assert!(!code.contains("dangerous_implicit_autorefs") && !code.contains("*const ["));
        let main = d.path().join("main.rs");
        let out = d.path().join("run");
        fs::write(&main, format!("{code}\nextern crate self as span_args;\n{DRIVER}"))?;
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "-O", "-Dwarnings", "-Dunsafe_op_in_unsafe_fn"])
                .arg(&main)
                .arg("-o")
                .arg(&out)
                .status()?
                .success(),
            "Rust rejected edited raw slice calls"
        );
        let run = Command::new(out).output()?;
        ensure!(run.status.success() && run.stdout == b"raw slice calls\n", "Rust control failed {run:?}");
    }
    Ok(())
}

#[test]
fn refuse_hidden_inputs_aliases_and_escapes() -> Result<()> {
    for (source, expected) in [
        (format!("{SOURCE}\npub fn take() {{ let _f = split::<u16>; }}"), "function escapes"),
        (SOURCE.replace("let count =", "let _also = input; let count ="), "function escapes"),
        (SOURCE.replace("let count =", "#[cfg(test)] let _also = input; let count ="), "function escapes"),
        (
            SOURCE.replace(
                "split(input as *const [u16])",
                "split(core::ptr::slice_from_raw_parts(input.as_ptr(), input.len()))",
            ),
            "function escapes",
        ),
        (SOURCE.replace("unsafe fn split", "unsafe extern \"C\" fn split"), "raw slice"),
        (
            SOURCE.replace(
                "split(input as *const [u16])",
                "split({ macro_rules! get { ($e:expr) => { $e } } get!(input as *const [u16]) })",
            ),
            "raw slice",
        ),
        (format!("{SOURCE}\nfn __take_slice() {{}}"), "reserved raw slice helper"),
    ] {
        let d = tempfile::tempdir()?;
        let g = setup(d.path(), &source)?;
        let r = Resolver::new(&g)?;
        let result = emit::generate(d.path(), "span_args", &g["span_args"], &BTreeMap::new(), &r);
        let err = result.expect_err(expected);
        ensure!(format!("{err:#}").contains(expected), "wanted {expected}, got {err:#}");
    }
    Ok(())
}
