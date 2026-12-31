mod reborrow;
use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const SOURCE: &str = include_str!("../../fixtures/drop_slices/lib.rs");

fn graph(base: &Path, code: &str) -> Result<Graph> {
    let src = base.join("source");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Graph::from([(
        "cleanup".into(),
        Package {
            src,
            edition: "2024".into(),
            profile: json!({"debug_assertions":false,"overflow_checks":false}),
            ..Default::default()
        },
    )]))
}

fn exercise(root: &Path, toolchain: Option<&Path>) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = graph(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["cleanup"];
    let (label, notes) = emit::generate(root, "cleanup", p, &BTreeMap::new(), &r)?;
    let report = notes.iter().find(|c| c["rule"] == "slice destruction").context("missing cleanup")?;
    assert_eq!(report["destructors"], 3);
    assert_eq!(report["removed_imports"][0]["before"], "use std::ptr;");
    let staged = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let generated = fs::read_to_string(&staged)?;
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    if let Some(toolchain) = toolchain {
        crate::probe::run(
            root,
            toolchain,
            &g,
            &["cleanup".into()],
            &BTreeMap::from([("cleanup".into(), label.clone())]),
            d.path(),
        )?;
        println!("cleanup evidence {} {label}", digest_bytes(SOURCE.as_bytes()));
        return Ok(());
    }
    let main = d.path().join("destructors.rs");
    let program = d.path().join("check");
    for body in [SOURCE, &generated] {
        fs::write(&main, format!("{body}\n{}", include_str!("../../fixtures/drop_slices/rust.rs")))?;
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "-Dwarnings", "-O"])
                .arg(&main)
                .arg("-o")
                .arg(&program)
                .status()?
                .success(),
            "Rust destructor build"
        );
        let run = Command::new(&program).output()?;
        ensure!(
            run.status.success() && run.stdout == b"drops in order, complete after unwind\n" && run.stderr.is_empty(),
            "destructor ordering or unwind failed {run:?}"
        );
        let asm = d.path().join("code.s");
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "--emit=asm", "-O"])
                .arg(&main)
                .arg("-o")
                .arg(&asm)
                .status()?
                .success(),
            "assembly build"
        );
        let text = fs::read_to_string(asm)?;
        let suffix = text.split_once("\nno_destructor:\n").context("missing no-destructor control")?.1;
        let instructions = suffix
            .lines()
            .take_while(|s| !s.starts_with(".Lfunc_end"))
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('.'))
            .collect::<Vec<_>>();
        assert_eq!(instructions, ["retq"]);
    }
    Ok(())
}

#[test]
fn preserve_unwind_zsts_and_trivial_elements() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), None)
}

#[test]
#[ignore = "audit/box_slice.py runs the strict build and reports any outstanding proof obligations"]
fn stage_cleanup() -> Result<()> {
    let (root, toolchain) = crate::staging::workspace()?;
    exercise(&root, Some(&toolchain))
}

#[test]
fn reject_escapes_cfg_changes_and_name_conflicts() -> Result<()> {
    for (s, reason) in [
        (
            SOURCE.replace(
                "unsafe { ptr::drop_in_place::<[T]>(wide)",
                "let observe=||wide; let _=observe; unsafe { ptr::drop_in_place::<[T]>(wide)",
            ),
            "observed outside",
        ),
        (SOURCE.replace("pub unsafe fn disarm", "#[cfg(not(test))]\npub unsafe fn disarm"), "varies under"),
        (SOURCE.to_owned() + "\nmod __rt_slice_cleanup {}\n", "name collision"),
    ] {
        let d = tempfile::tempdir()?;
        let g = graph(d.path(), &s)?;
        let r = Resolver::new(&g)?;
        let e = emit::generate(d.path(), "cleanup", &g["cleanup"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{e:#}").contains(reason), "{e:#}");
    }
    Ok(())
}

#[test]
fn unrelated_names_are_unchanged() -> Result<()> {
    let s = "fn drop_in_place<T:?Sized>(_: *mut T){} pub fn f(x: *mut u32){drop_in_place(core::ptr::slice_from_raw_parts_mut(x,1))}";
    let d = tempfile::tempdir()?;
    let g = graph(d.path(), s)?;
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(d.path(), "cleanup", &g["cleanup"], &BTreeMap::new(), &r)?;
    assert!(!changes.iter().any(|c| c["rule"] == "slice destruction"));
    assert_eq!(fs::read_to_string(d.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?, s);
    Ok(())
}
