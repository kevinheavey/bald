use super::*;
use crate::{emit, graph};
use serde_json::{Value, json};
use std::process::Command;
use syn::{Item, spanned::Spanned};
mod conversions;
mod packets;
mod recovery;
mod validation_cases;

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
    let error = plan.publish(tmp.path(), &p.src, "codes", &BTreeMap::new()).unwrap_err();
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
fn locked_package() -> Result<Package> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let key = "bstr@1.13.1";
    let g = graph::load(repo, &[key.into()], false, &["--release".into()])?;
    Ok(g[&graph::root_key(&g, key)?].clone())
}

fn locked(tmp: &Path) -> Result<Package> {
    let package = locked_package()?;
    let text = fs::read_to_string(package.src.join("utf8.rs"))?;
    let p = input(tmp, "mod utf8;\npub use utf8::{decode, decode_lossy, decode_step};\n")?;
    let mut module = String::from("use core::{char, cmp};\n");
    let mut count = 0;
    for item in syn::parse_file(&text)?.items {
        let part = match &item {
            Item::Const(c) => {
                matches!(c.ident.to_string().as_str(), "ACCEPT" | "REJECT" | "CLASSES" | "STATES_FORWARD")
            }
            Item::Fn(f) => matches!(f.sig.ident.to_string().as_str(), "decode" | "decode_lossy" | "decode_step"),
            _ => false,
        };
        if part {
            count += 1;
            module.push_str(&text[item.span().byte_range()]);
            module.push('\n');
        }
    }
    ensure!(count == 7, "locked decoder changed");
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
    assert_eq!(details["checked_width"], true);
    assert_eq!(details["utf8_spelling"], true);
    assert_eq!(details["lossy_width"], true);
    assert_eq!(details["iterator_progress"], false);
    let w = details["windows"].as_array().context("missing certificate")?;
    assert_eq!(w.len(), 9);
    assert!(w.contains(&json!([24, 896, 17407])));
    let module = tmp.path().join(label.trim_start_matches("//")).join("src/utf8/rattle_byte_machine.rt");
    let contents = fs::read_to_string(module)?;
    assert!(contents.contains("ensures { Edge state.old cp.old b state.new cp.new }"));
    assert!(contents.contains("Written bytes result.0 result.1"));
    Ok(())
}

// Relabel every row (including the endpoints) and swap the continuation
// classes used on opposite sides of the U+0800 and surrogate boundaries.
fn permute(p: &Package) -> Result<()> {
    let file = p.src.join("utf8.rs");
    let text = fs::read_to_string(&file)?;
    let mut edits = Vec::new();
    for item in syn::parse_file(&text)?.items {
        let Item::Const(c) = item else { continue };
        let value = match c.ident.to_string().as_str() {
            "ACCEPT" => "24".to_owned(),
            "REJECT" => "12".to_owned(),
            "CLASSES" => {
                let mut tags = syntax::array(&c.expr).context("bad tags")?;
                for class in &mut tags {
                    *class = match *class {
                        1 => 7,
                        7 => 1,
                        n => n,
                    };
                }
                format!("{tags:?}")
            }
            "STATES_FORWARD" => {
                let syn::Expr::Reference(r) = &*c.expr else { anyhow::bail!("expected slice") };
                let mut entries = syntax::array(&r.expr).context("bad rows")?;
                ensure!(entries.len() == 108, "unexpected table length");
                for row in entries.as_chunks_mut::<12>().0 {
                    row.swap(1, 7);
                    for target in row {
                        *target = (*target + 12) % 108;
                    }
                }
                entries.rotate_right(12);
                format!("&{entries:?}")
            }
            _ => continue,
        };
        edits.push((c.expr.span().byte_range(), value));
    }
    assert_eq!(edits.len(), 4);
    let mut edited = text;
    for (span, value) in edits.into_iter().rev() {
        edited.replace_range(span, &value);
    }
    fs::write(file, edited)?;
    Ok(())
}

#[test]
#[ignore = "stock theorem for independently reordered UTF-8 states and classes"]
fn relabeled_decoder() -> Result<()> {
    check_decoder(true)
}

#[test]
#[ignore = "strict stock Rattle proof, all scalars, all zero-to-two-byte inputs and malformed prefixes"]
fn strict_decoder() -> Result<()> {
    check_decoder(false)
}

fn check_decoder(permuted: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = locked(tmp.path())?;
    if permuted {
        permute(&p)?;
    }
    let (label, edits) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    let details = edits.iter().find(|e| e["rule"] == "byte_machine").context("missing decoder")?;
    assert_eq!(details["utf8_spelling"], true);
    let rows = &details["bindings"];
    assert_eq!(rows["accept"], if permuted { "24" } else { "12" });
    assert_eq!(rows["f4"], if permuted { "0" } else { "96" });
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

pub(super) fn reject_edit(root: &Path, label: &str, file: &str, from: &str, to: &str) -> Result<String> {
    let positive = root.join(label.trim_start_matches("//"));
    let base = fs::read_to_string(positive.join(file))?;
    assert_eq!(base.matches(from).count(), 1);
    let bad = tempfile::Builder::new().prefix("invalid_transition_").tempdir_in(root)?;
    let copy = bad.path().join("octets");
    fs::create_dir(&copy)?;
    for name in ["src", "proofs", "specs"] {
        emit::copy(&positive.join(name), &copy.join(name))?;
    }
    fs::copy(positive.join("BUILD.bazel"), copy.join("BUILD.bazel"))?;
    fs::write(copy.join(file), base.replace(from, to))?;
    let target = format!("//{}/octets", bad.path().file_name().unwrap().to_string_lossy());
    let out = Command::new("bazel").current_dir(root).args(["build", "--jobs=1", &target]).output()?;
    let log = String::from_utf8(out.stderr)?;
    ensure!(out.status.code() == Some(1), "unexpected build status {}: {log}", out.status);
    Ok(log)
}

#[test]
#[ignore = "stock checker must reject surrogates, values above U+10FFFF and incorrect spellings"]
fn invalid_transition_proofs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = locked(tmp.path())?;
    let (label, _) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    for (from, to) in [
        ("0, 24, 0, 0, 0, 0, 0, 0, 0, 24,", "0, 24, 0, 0, 0, 0, 0, 24, 0, 24,"),
        ("0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,", "0, 36, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0,"),
    ] {
        let log = reject_edit(&root, &label, "src/utf8.rs", from, to)?;
        ensure!(
            log.contains("/proofs/ByteMachine.antt:")
                && log.contains("expected type `false ≡ true`")
                && log.contains("step classes table refl")
                && log.lines().filter(|s| s.starts_with("error:")).count()
                    == 1 + usize::from(log.contains("spelling classes table refl")),
            "wrong decoder proof failure: {log}"
        );
    }
    // Reading C0 as a single byte yields a scalar, U+00C0. Its UTF-8
    // spelling is C3 80. The width and scalar checks alone miss this.
    let log = reject_edit(&root, &label, "src/utf8.rs", "8,8,2,2,2,", "0,8,2,2,2,")?;
    ensure!(
        log.contains("/proofs/ByteMachine.antt:")
            && log.contains("false ≡ true")
            && log.contains("spelling classes table refl")
            && !log.contains("step classes table refl")
            && log.lines().any(|s| s == "found 1 error"),
        "wrong spelling proof failure: {log}"
    );
    Ok(())
}

const LOOPS: &str = r#"
pub fn accepts(bytes:&[u8],quick:bool) -> bool {
    fn rapid(input:&[u8])->bool {
        let mut row=DONE;
        let mut cursor=0;
        while cursor<input.len() {
            let value=input[cursor];
            if row==DONE && value<128 {
                cursor+=1;
                continue;
            }
            row = jump(row, value);
            if row==BAD {return false;}
            cursor+=1;
        }
        row==DONE
    }
    fn careful(input:&[u8])->bool {
        let mut row=DONE;
        for (pos,&value) in input.iter().enumerate(){
            row = jump(row, value);
            if row==BAD || pos==usize::MAX {return false;}
        }
        row==DONE
    }
    fn jump(row: usize, value: u8) -> usize {
        let k=TAGS[value as usize];
        unsafe { *EDGES.get_unchecked(row + k as usize) as usize }
    }
    if quick {rapid(bytes)} else {careful(bytes)}
}
"#;

#[test]
fn recheck_calls_and_tables_in_each_loop() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let good = synthetic() + LOOPS;
    let try_code = |text: &str| -> Result<_> {
        let p = input(tmp.path(), text)?;
        let rows = r.discover("octets", &p, &p.src)?;
        check(&p.src, "octets", &p, &r, &rows)?.context("missed machine")
    };
    let plan = try_code(&good)?;
    let bounds = plan.validator.context("missed inner validator")?;
    assert_eq!(bounds.edited.matches("EDGES.get_unchecked").count(), 2);
    assert!(!bounds.edited.contains("jump("));
    assert_eq!(plan.names["max"], "4");
    assert_eq!(plan.names["offset"], "1");
    for different in [
        good.replace("let mut row=DONE;", "let mut row=0;"),
        good.replace("row = jump(row, value);", "_ = jump(row, value);"),
    ] {
        assert!(try_code(&different)?.validator.is_none());
    }
    for (bad, diagnostic) in [
        (
            good.replace("let mut cursor=0;", "const TAGS:[u8;256]=[1;256]; let mut cursor=0;"),
            "inlining changed a byte table",
        ),
        (
            good.replace("if quick {rapid(bytes)}", "let _other=jump; if quick {rapid(bytes)}"),
            "exactly two local calls",
        ),
    ] {
        let Err(error) = try_code(&bad) else { anyhow::bail!("accepted a lookup with changed resolution") };
        ensure!(error.to_string().contains(diagnostic), "{error:#}");
        assert_eq!(fs::read_to_string(tmp.path().join("src/lib.rs"))?, bad);
    }
    Ok(())
}

#[test]
#[ignore = "stock checker must reject an out-of-bound row even if the decoder never visits it"]
fn invalid_row_bound() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = input(tmp.path(), &(synthetic() + LOOPS))?;
    let (label, _) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    // Neither row zero nor this entry is reachable. Only the stronger
    // whole-table bound used by both unchecked loads must stop checking.
    let log = reject_edit(&root, &label, "src/lib.rs", "[0,1,2,4,2,1]", "[5,1,2,4,2,1]")?;
    ensure!(
        log.matches("/proofs/ByteBounds.antt:").count() == 2
            && log.matches("`true` (expected), right after `bounded 4 (private.EDGES-value").count() == 2
            && log.contains("refl (k.loop-pos.row +")
            && log.contains("refl (k.loop-cursor.row +")
            && log.lines().any(|s| s == "found 2 errors")
            && !log.contains("/proofs/ByteMachine.antt:"),
        "wrong lookup proof failure: {log}"
    );
    Ok(())
}

#[test]
#[ignore = "strict stock verdict for renamed transitions in while/for loops"]
fn strict_closed_lookups() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = input(tmp.path(), &(synthetic() + LOOPS))?;
    let (label, edits) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    ensure!(edits.iter().any(|e| e["rule"] == "byte_machine" && e["checked_lookups"] == 2), "missing closed lookups");
    let driver = tmp.path().join("main.rs");
    fs::write(
        &driver,
        r#"
fn main(){
    let mut accepted=0;
    for a in 0..256u32 {
        for b in 0..256u32 {
            let data=[a as u8,b as u8];
            let ok=octets::accepts(&data,true);
            assert_eq!(ok,octets::accepts(&data,false));
            if ok {accepted+=1;}
            assert_eq!(octets::read(&data).is_some(),a < 254 || b < 254);
        }
    }
    assert_eq!(accepted,65024);
    println!("{accepted}");
}
"#,
    )?;
    crate::compare::run_units(&root, &[("octets".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing transition client")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict table lookup verdict"
    );
    eprintln!("closed table verdict {client}");
    Ok(())
}

fn packet_reader() -> String {
    // A small protocol with nonzero acceptance and rejection states. A
    // unit can consume its first byte without consulting the two tables.
    let code = synthetic();
    let (tables, _) = code.split_once("pub fn read(").unwrap();
    tables.to_owned()
        + r#"
use std::cmp;
#[inline]
pub fn field<T:AsRef<[u8]>>(packet:T)->(Option<char>,usize) {
    let body = packet.as_ref();
    match body.first() {
        None => return (None,0),
        Some(&tag) if tag <= 127 => return (Some(tag as char),1),
        _ => {}
    }
    let (mut pos, mut accumulator, mut cursor)=(DONE,0,0);
    while cursor < body.len() {
        advance(&mut pos,&mut accumulator,body[cursor]);
        cursor+=1;
        if pos==DONE {
            let letter=unsafe { char::from_u32_unchecked(accumulator) };
            return (Some(letter),cursor);
        } else if pos==BAD {
            return (None,cmp::max(1,cursor.saturating_sub(1)));
        }
    }
    (None,cursor)
}
"#
}

#[test]
fn width_requires_the_selected_unsigned_operation() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let try_code = |code: &str| -> Result<_> {
        let p = input(tmp.path(), code)?;
        let rows = r.discover("report", &p, &p.src)?;
        check(&p.src, "report", &p, &r, &rows)?.context("missing field decoder")
    };
    let good = packet_reader();
    let plan = try_code(&good)?;
    assert!(plan.reader.is_some());
    let plain = plan.module("report", false)?;
    assert!(plain.contains("1usize.max(cursor.saturating_sub(1))"));
    assert!(!plain.contains("ensures"));
    assert!(plan.module("report", true)?.contains("T-AsSlice.as_ref_gives packet bytes"));
    let shadow = "mod cmp {pub fn max(_:usize, b:usize)->usize {b}}";
    for code in [
        good.replace("use std::cmp;", shadow),
        good.replace("max(1,", "max(2,"),
        good.replace("body.first()", "body.last()"),
        good.replace("return (Some(letter),cursor);", "return (Some(letter),1);"),
    ] {
        let plan = try_code(&code)?;
        assert!(plan.reader.is_none());
        assert!(!plan.module("report", true)?.contains("1usize.max("));
        assert_eq!(fs::read_to_string(tmp.path().join("src/lib.rs"))?, code);
    }
    let changed = good.replace("use std::cmp;", &format!("#[cfg(not(test))] use std::cmp;\n#[cfg(test)] {shadow}"));
    let Err(error) = try_code(&changed) else { anyhow::bail!("accepted test-only maximum") };
    ensure!(error.to_string().contains("differs by configuration"), "{error:#}");
    Ok(())
}

#[test]
#[ignore = "stock checker must reject zero width for a nonempty invalid prefix"]
fn reject_nonadvancing_reader() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = locked(tmp.path())?;
    let (label, _) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    let log = reject_edit(&root, &label, "src/utf8/rattle_byte_machine.rt", "1usize.max(", "0usize.max(")?;
    ensure!(
        log.contains("/proofs/ByteWidth.antt:")
            && log.contains("k.max.ensures.value")
            && log.lines().any(|s| s == "found 1 error"),
        "wrong zero width failure: {log}"
    );
    Ok(())
}
