use super::*;
use crate::{emit, graph};
use serde_json::{Value, json};
use std::process::Command;
use syn::{Item, spanned::Spanned};

fn synthetic() -> String {
    let mut tags = [0u8; 256];
    tags[254..].fill(1);
    format!("const TAGS: [u8;256] = {tags:?};\n")
        + r#"
const DONE:usize = 2;
const BAD:usize = 1;
const EDGES:&[u8] = &[0,1,2,4,2,1];
#[inline]
pub fn advance(row:&mut usize, accum:&mut u32, arg:u8) {
    let kind=TAGS[arg as usize];
    let arg=u32::from(arg);
    if *row == DONE {
        *accum = (255 >> kind) & arg;
    } else {
        *accum = (arg & 63) | (*accum << 6);
    }
    *row = EDGES[*row + kind as usize] as usize;
}
pub fn read(buf:&[u8]) -> Option<char> {
    let (mut active,mut x,mut j) = (DONE,0,0);
    while j < buf.len() {
        advance(&mut active,&mut x,buf[j]);
        j += 1;
        if active == DONE {
            let result = unsafe { char::from_u32_unchecked(x) };
            return Some(result);
        } else if active == BAD {return None;}
    }
    None
}
"#
}

fn input(path: &Path, text: &str) -> Result<Package> {
    let src = path.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2021".into(), ..Package::default() })
}

#[test]
fn renamed_transition_and_nonzero_rejection() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let r = graph::Graph::new();
    let resolver = Resolver::new(&r)?;
    let code = synthetic();
    let p = input(tmp.path(), &code)?;
    let (label, changes) = emit::generate(tmp.path(), "codes", &p, &BTreeMap::new(), &resolver)?;
    let report = changes.iter().find(|c| c["rule"] == "byte_machine").context("missing byte certificate")?;
    assert_eq!(report["windows"], json!([[4, 126, 127]]));
    let stage = tmp.path().join(label.trim_start_matches("//"));
    let proof = fs::read_to_string(stage.join("proofs/ByteMachine.antt"))?;
    assert!(proof.contains("rattle_byte_machine-advance-returns"));
    assert!(proof.contains("(k.advance.ensures.value k.loop-j.invariant).1 k.if-active-eq1.is"));
    assert!(proof.contains("k.if-row-eq2.accum"));
    let module = fs::read_to_string(stage.join("src/rattle_byte_machine.rt"))?;
    let body = code.split_once("arg:u8) ").unwrap().1.split_once("\npub fn read").unwrap().0;
    assert!(module.ends_with(&format!(" {body}\n")));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, code);
    Ok(())
}

#[test]
fn unsupported_evidence_does_not_move_code() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let sample = synthetic();
    for code in [
        sample.replace("<< 6", "<< 7"),
        sample.replace("arg & 63", "arg & 31"),
        sample.replace("active == DONE", "active != BAD"),
        sample.replace("advance(&mut", "if j == 1 { return None; }\nadvance(&mut"),
        format!("mod char {{pub unsafe fn from_u32_unchecked(_:u32)->char {{'a'}}}}\n{sample}"),
    ] {
        let p = input(tmp.path(), &code)?;
        let records = r.discover("codes", &p, &p.src)?;
        assert!(check(&p.src, "codes", &p, &r, &records)?.is_none());
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, code);
    }
    Ok(())
}

#[test]
fn reject_test_only_shadow_and_stale_proof_inputs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let code = synthetic();
    let p = input(
        tmp.path(),
        &format!("#[cfg(test)] mod char {{pub unsafe fn from_u32_unchecked(_:u32)->char {{'x'}}}}\n{code}"),
    )?;
    let rows = r.discover("codes", &p, &p.src)?;
    let Err(error) = check(&p.src, "codes", &p, &r, &rows) else { anyhow::bail!("accepted a changed test decoder") };
    ensure!(error.to_string().contains("differs by configuration"), "{error:#}");
    let p = input(tmp.path(), &code)?;
    let rows = r.discover("codes", &p, &p.src)?;
    let plan = check(&p.src, "codes", &p, &r, &rows)?.context("missed clean decoder")?;
    fs::write(p.src.join("lib.rs"), code.replace("[0,1,2,4,2,1]", "[0,1,2,4,1,1]"))?;
    let error = plan.publish(&p.src, "codes", &BTreeMap::new()).unwrap_err();
    ensure!(error.to_string().contains("decoder changed"), "{error:#}");
    ensure!(!p.src.join("rattle_byte_machine.rt").exists(), "published before validation");
    Ok(())
}

#[test]
fn reject_bad_table_offsets_shifts_and_pending_cycles() {
    let mut m = automaton::Tables { classes: [0; 256], transitions: vec![0, 1], accept: 1, reject: 0 };
    assert_eq!(m.windows().unwrap(), vec![]);
    m.classes[1] = 32;
    assert!(m.windows().unwrap_err().to_string().contains("shift"));
    m.classes[1] = 1;
    assert!(m.windows().unwrap_err().to_string().contains("incomplete"));
    m.transitions.extend([3, 0, 3]);
    assert!(m.windows().unwrap_err().to_string().contains("overflows"));
}

// These are exact Rust items, including the supplied tables, doc comments
// and inline attributes. Never replace the selected package with this unit.
fn locked(tmp: &Path) -> Result<Package> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let key = "bstr@1.13.1";
    let g = graph::load(repo, &[key.into()], false, &["--release".into()])?;
    let package = &g[&graph::root_key(&g, key)?];
    let text = fs::read_to_string(package.src.join("utf8.rs"))?;
    let p = input(tmp, "mod utf8;\npub use utf8::{decode, decode_step};\n")?;
    let mut module = String::from("use core::{char, cmp};\n");
    let mut count = 0;
    for item in syn::parse_file(&text)?.items {
        let part = match &item {
            Item::Const(c) => {
                matches!(c.ident.to_string().as_str(), "ACCEPT" | "REJECT" | "CLASSES" | "STATES_FORWARD")
            }
            Item::Fn(f) => matches!(f.sig.ident.to_string().as_str(), "decode" | "decode_step"),
            _ => false,
        };
        if part {
            count += 1;
            module.push_str(&text[item.span().byte_range()]);
            module.push('\n');
        }
    }
    ensure!(count == 6, "locked decoder changed");
    fs::write(p.src.join("utf8.rs"), module)?;
    Ok(Package { edition: package.edition.clone(), profile: package.profile.clone(), ..p })
}

#[test]
#[ignore = "checks the selected locked decoder with rustc"]
fn selected_transition() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = locked(tmp.path())?;
    let (label, edits) = emit::generate(tmp.path(), "octets", &p, &BTreeMap::new(), &r)?;
    let details = edits.iter().find(|e| e["rule"] == "byte_machine").context("missing byte machine")?;
    let w = details["windows"].as_array().context("missing certificate")?;
    assert_eq!(w.len(), 9);
    assert!(w.contains(&json!([24, 896, 17407])));
    let module = tmp.path().join(label.trim_start_matches("//")).join("src/utf8/rattle_byte_machine.rt");
    assert!(fs::read_to_string(module)?.contains("ensures { Step state.old cp.old state.new cp.new }"));
    Ok(())
}

#[test]
#[ignore = "strict stock Rattle proof, all scalars, all zero-to-two-byte inputs and malformed prefixes"]
fn strict_decoder() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = locked(tmp.path())?;
    let (label, edits) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    ensure!(edits.iter().any(|e| e["rule"] == "byte_machine"), "missing scalar contract");
    let driver = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/byte_decoder.rs");
    eprintln!("strict byte decoder library {label}");
    crate::compare::run_units(&root, &[("octets".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing decoder client")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["runs"]["rattle"][0]["stdout"]["newlines"] == 68354
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict decoder verdict"
    );
    eprintln!("strict byte decoder verdict {client}");
    Ok(())
}

#[test]
#[ignore = "stock checker must reject tables admitting surrogates and values above U+10FFFF"]
fn invalid_transition_proofs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = locked(tmp.path())?;
    let (label, _) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    let positive = root.join(label.trim_start_matches("//"));
    let file = "src/utf8.rs";
    let base = fs::read_to_string(positive.join(file))?;
    for (from, to) in [
        ("0, 24, 0, 0, 0, 0, 0, 0, 0, 24,", "0, 24, 0, 0, 0, 0, 0, 24, 0, 24,"),
        ("0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,", "0, 36, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0,"),
    ] {
        assert_eq!(base.matches(from).count(), 1);
        let bad = tempfile::Builder::new().prefix("invalid_scalar_").tempdir_in(&root)?;
        let copy = bad.path().join("octets");
        fs::create_dir(&copy)?;
        for name in ["src", "proofs", "specs"] {
            emit::copy(&positive.join(name), &copy.join(name))?;
        }
        fs::copy(positive.join("BUILD.bazel"), copy.join("BUILD.bazel"))?;
        fs::write(copy.join(file), base.replace(from, to))?;
        let target = format!("//{}/octets", bad.path().file_name().unwrap().to_string_lossy());
        let out = Command::new("bazel").current_dir(&root).args(["build", "--jobs=1", &target]).output()?;
        let log = String::from_utf8(out.stderr)?;
        ensure!(
            out.status.code() == Some(1)
                && log.contains("/proofs/ByteMachine.antt:")
                && log.contains("expected type `false ≡ true`")
                && log.contains("step classes table refl")
                && log.lines().filter(|s| s.starts_with("error:")).count() == 1
                && log.lines().any(|s| s == "found 1 error"),
            "wrong decoder proof failure: {log}"
        );
    }
    Ok(())
}
