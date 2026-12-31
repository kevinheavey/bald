use super::*;
use crate::graph::{self, Package};
use std::process::Command;

const OWNER: &str = include_str!("../../fixtures/reach/tail_fields/owner.rs");
const READER: &str = include_str!("../../fixtures/reach/tail_fields/reader.rs");

const SINGLE_OWNER: &str = r#"
#![deny(non_snake_case)]
pub struct Ticket { pub bytes: Vec<u8>, pub offset: usize, _id: u64 }
pub fn ticket(bytes: Vec<u8>) -> Ticket { Ticket { bytes, offset: 17, _id: 9 } }
"#;
const SINGLE_READER: &str = r#"
#[inline(never)]
pub fn get(buf: Vec<u8>) -> (usize, Box<[u8]>) {
    let ticket = holder::ticket(buf);
    let position = ticket.offset;
    let output = ticket.bytes.into_boxed_slice();
    (position, output)
}
#[test]
fn same_data() {
    for count in [0, 1, 31, 4096] {
        let buf = vec![0x45; count];
        let addr = buf.as_ptr();
        let (position, result) = get(buf);
        assert_eq!(position, 17);
        assert_eq!(result.as_ptr(), addr);
        assert_eq!(result.as_ref(), vec![0x45; count].as_slice());
    }
}
"#;

#[test]
fn consuming_a_field_before_a_call_can_leave_copy_fields() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path(), SINGLE_READER)?;
    let source = g["holder"].src.join("lib.rs");
    fs::write(&source, SINGLE_OWNER)?;
    native(tmp.path(), &g)?;
    let mut failures = vec![];
    let (checked, staged) = automatic(&g, &graph::order(&g), &mut failures)?;
    assert!(failures.is_empty(), "{failures:?}");
    let staged = staged.context("missing field extraction")?;
    for name in ["holder", "reader"] {
        let change = &staged.edits[name];
        assert_eq!(change["rule"], "owned field extraction");
        assert_eq!(change["sites"][0]["reason"], "sole owning field");
        assert_eq!(change["sites"][0]["cleanup"], json!([]));
    }
    let extract = "::holder::__rattle_extract_ticket_bytes(ticket)";
    assert_eq!(
        fs::read_to_string(checked["reader"].src.join("lib.rs"))?,
        SINGLE_READER.replace("ticket.bytes", extract)
    );
    assert_eq!(fs::read_to_string(source)?, SINGLE_OWNER);
    native(tmp.path(), &checked)
}

#[test]
fn only_a_fresh_unobserved_owner_may_be_consumed_early() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path(), SINGLE_READER)?;
    let source = g["holder"].src.join("lib.rs");
    fs::write(&source, SINGLE_OWNER)?;
    let reader = &g["reader"];
    let resolver = Resolver::new(&g)?;
    let original = "let position = ticket.offset;";
    for statement in [
        "let ptr = &raw const ticket; let position = unsafe { (*ptr).offset };",
        "let ptr = &raw const ticket.offset; let position = unsafe { *ptr };",
        "let position = *std::hint::black_box(&ticket.offset);",
        "let position = ticket.offset; let _borrow = &ticket;",
        "let position = ticket.offset; let ticket = std::hint::black_box(ticket); let _ = &ticket.bytes;",
    ] {
        fs::write(reader.src.join("lib.rs"), SINGLE_READER.replace(original, statement))?;
        for test in [false, true] {
            assert!(resolver.tail_fields("reader", reader, test)?.is_empty(), "{statement}");
        }
    }
    let text = SINGLE_READER.replace(original, "").replace("(position, output)", "(ticket.offset, output)");
    fs::write(reader.src.join("lib.rs"), text)?;
    assert!(resolver.tail_fields("reader", reader, false)?.is_empty());
    drop(resolver);
    // Absence of drop glue alone cannot justify consuming a linear value.
    let linear = SINGLE_OWNER.replace("_id: u64", "_id: Tag").replace("_id: 9", "_id: Tag");
    fs::write(source, format!("{linear}\nstruct Tag;"))?;
    fs::write(reader.src.join("lib.rs"), SINGLE_READER)?;
    let resolver = Resolver::new(&g)?;
    assert!(resolver.tail_fields("reader", reader, false)?.is_empty());
    Ok(())
}

fn fixture(dir: &Path, consumer: &str) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, body) in [("holder", OWNER), ("reader", consumer)] {
        let src = dir.join(name);
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), body)?;
        let mut package = Package { src, edition: "2024".into(), ..Default::default() };
        if name == "reader" {
            package.deps.insert("holder".into());
        }
        graph.insert(name.into(), package);
    }
    Ok(graph)
}

fn native(dir: &Path, g: &Graph) -> Result<()> {
    let lib = dir.join("libholder.rlib");
    let bin = dir.join("reader-test");
    for optimize in ["0", "3"] {
        for name in ["holder", "reader"] {
            let mut cmd = Command::new("rustc");
            cmd.args(["--edition=2024", "--crate-name", name, "--cap-lints=allow"])
                .arg(format!("-Copt-level={optimize}"))
                .arg(g[name].src.join("lib.rs"));
            if name == "holder" {
                cmd.args(["--crate-type=lib", "-o"]).arg(&lib);
            } else {
                cmd.args(["--test", "--extern"]).arg(format!("holder={}", lib.display())).arg("-o").arg(&bin);
            }
            ensure!(cmd.status()?.success(), "failed to compile {name}");
        }
        ensure!(Command::new(&bin).status()?.success(), "order or ownership changed");
    }
    Ok(())
}

#[test]
fn preserves_address_and_drop_order() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut g = fixture(tmp.path(), READER)?;
    native(tmp.path(), &g)?;
    let order = graph::order(&g);
    let mut failures = vec![];
    let candidates = discover(&g, &order, &mut failures)?;
    assert!(failures.is_empty());
    assert_eq!(candidates, BTreeSet::from(["reader".into()]));
    let result = stage(&mut g, &order, &candidates)?;
    assert_eq!(result.edits.len(), 2);
    assert_eq!(result.edits["reader"]["sites"][0]["cleanup"], json!(["first", "second"]));
    assert_eq!(fs::read_to_string(tmp.path().join("holder/lib.rs"))?, OWNER);
    assert_eq!(fs::read_to_string(tmp.path().join("reader/lib.rs"))?, READER);
    let owner = fs::read_to_string(g["holder"].src.join("lib.rs"))?;
    assert!(owner.starts_with(OWNER));
    assert!(owner.contains("#[inline(always)]"));
    native(tmp.path(), &g)
}

#[test]
fn refuses_intervening_operations() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut g = fixture(tmp.path(), READER)?;
    let resolver = Resolver::new(&g)?;
    let p = &g["reader"];
    let path = p.src.join("lib.rs");
    let expr = "Some((parcel.names, tag))";
    for replacement in [
        "{let names=parcel.names; log.set(8); Some((names,tag))}",
        "Some((parcel.names, log.get() as u32))",
        "{ let pending=Vec::<u32>::with_capacity(12); let names=parcel.names; drop(pending); Some((names,tag)) }",
        "{ let names=parcel.names; if log.get()==0 {Some((names,tag))}else{None} }",
        "Some((parcel.names.clone(), tag))",
    ] {
        let code = READER.replace(expr, replacement);
        assert_ne!(code, READER);
        fs::write(&path, code)?;
        for test in [false, true] {
            let trace = resolver.tail_fields("reader", p, test)?;
            ensure!(trace.is_empty(), "accepted {replacement}: {trace}");
        }
    }
    drop(resolver);
    fs::write(&path, READER.replace("pub fn read", "#[cfg(test)] pub fn read"))?;
    let order = graph::order(&g);
    let err = stage(&mut g, &order, &BTreeSet::from(["reader".into()])).err().context("accepted test-only move")?;
    ensure!(err.to_string().contains("differ in test mode"), "unexpected error {err}");
    Ok(())
}

#[test]
fn isolates_a_rejected_consumer() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut graph = fixture(tmp.path(), READER)?;
    let mut other = graph["reader"].clone();
    other.src = tmp.path().join("conditional");
    fs::create_dir(&other.src)?;
    fs::write(
        other.src.join("lib.rs"),
        READER.replace("pub fn read", "#[cfg(not(test))] pub fn read").split("#[test]").next().unwrap(),
    )?;
    graph.insert("conditional".into(), other);
    let order = graph::order(&graph);
    let mut failures = vec![];
    let (inputs, staged) = automatic(&graph, &order, &mut failures)?;
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].0, "conditional");
    assert!(failures[0].1.contains("differ in test mode"));
    assert_eq!(inputs["conditional"].src, graph["conditional"].src);
    assert_ne!(inputs["reader"].src, graph["reader"].src);
    assert_eq!(staged.unwrap().edits.len(), 2);
    Ok(())
}
