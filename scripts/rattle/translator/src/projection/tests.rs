use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const INPUT: &str = r#"
#![deny(warnings)]
pub trait Reader {
    type Offset:Copy;
    fn length(&self)->Self::Offset;
}
pub struct Row<R, O=<R as Reader>::Offset>
where R: Reader<Offset=O>, O:Copy { pub length:O, pub source:R }
pub enum Item<R, O=<R as Reader>::Offset>
where R: Reader<Offset=O>, O:Copy { Some(Row<R,O>), Empty }
pub trait Read<R, O=<R as Reader>::Offset>
where R: Reader<Offset=O>, O:Copy { fn value(&self, input:R)->O; }
pub fn read<R:Reader>(input:R)->Row<R>{Row{length:input.length(),source:input}}
pub fn promote<R:Reader>(row:Row<R>)->Item<R>{Item::Some(row)}
pub fn amount<T:Reader,V:Read<T>>(v:V,t:T)->T::Offset{v.value(t)}
pub fn plus(v:u32)->u32{v.wrapping_add(1)}
"#;
const DRIVER: &str = r#"
use pages::{Reader,Row,Item,Read,read,promote,amount,plus};
struct Input(u32);
struct Other(u64);
struct Get;
impl Reader for Input { type Offset=u32; fn length(&self)->u32{self.0} }
impl Reader for Other { type Offset=u64; fn length(&self)->u64{self.0} }
impl Read<Input> for Get { fn value(&self, source:Input)->u32{source.length()} }
fn explicit<R:Reader<Offset=O>,O:Copy>(row:Row<R,O>)->Row<R>{row}
fn measure<R:Reader>(value:Item<R>)->Option<R::Offset>{
    match value{Item::Some(row)=>Some(row.length),Item::Empty=>None}
}
fn main(){
    let row:Row<Input>=read(Input(21));
    assert_eq!(measure(promote(explicit(row))),Some(21u32));
    assert_eq!(measure(promote(read(Other(9000000000)))),Some(9000000000u64));
    assert_eq!(amount(Get,Input(11)),11);
    assert_eq!(plus(3),4);
    println!("ok");
}
"#;

fn graph(root: &Path, text: &str) -> Result<Graph> {
    let src = root.join("pages");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Graph::from([("pages".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn run(root: &Path, strict: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = tmp.path();
    let g = graph(out, INPUT)?;
    let r = Resolver::new(&g)?;
    let p = &g["pages"];
    let (label, edits) = emit::generate(root, "pages", p, &BTreeMap::new(), &r)?;
    let proof = edits.iter().find(|e| e["rule"] == "associated type defaults").context("missing checked defaults")?;
    assert_eq!(proof["edits"].as_array().unwrap().len(), 3);
    let results = proof["comparisons"].as_array().unwrap();
    assert_eq!(results.len(), 2);
    assert!(results.iter().all(|c| c["records"].as_u64().unwrap() >= 3));
    let file = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let staged = fs::read_to_string(&file)?;
    assert_eq!(staged.matches("Reader<Offset=O>").count(), 3);
    assert_eq!(staged.matches("pub trait Projection").count(), 3);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    let client = out.join("client.rs");
    fs::write(&client, DRIVER)?;
    // A private trait can compile in the provider and make its public
    // default unusable from a separate crate. Compile the generated Rust
    // and intentionally omit the argument in both generic and concrete calls.
    let lib = out.join("libpages.rlib");
    ensure!(
        Command::new("rustc")
            .args(["--edition=2024", "--crate-name=pages", "--crate-type=lib"])
            .arg(&file)
            .arg("-o")
            .arg(&lib)
            .status()?
            .success(),
        "staged library failed"
    );
    let caller = |file: &Path| {
        Command::new("rustc")
            .args(["--edition=2024", "--extern"])
            .arg(format!("pages={}", lib.display()))
            .arg(file)
            .arg("-o")
            .arg(out.join("client"))
            .output()
    };
    let result = caller(&client)?;
    ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let call = Command::new(out.join("client")).output()?;
    assert!(call.status.success() && call.stdout == b"ok\n");
    let wrong = out.join("wrong.rs");
    fs::write(&wrong, DRIVER.replace("let row:Row<Input>", "let row:Row<Input,u64>"))?;
    let rejection = caller(&wrong)?;
    ensure!(
        !rejection.status.success() && String::from_utf8_lossy(&rejection.stderr).contains("type mismatch resolving"),
        "missing equality rejection"
    );
    if strict {
        crate::compare::run_units(root, &[("pages".into(), p, &label)], &client, Default::default(), out, &r)?;
    }
    Ok(())
}

#[test]
fn keeps_defaults_and_explicit_equality_for_downstream_rust() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_associated_defaults() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn changed_body_and_incomplete_records_are_rejected() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = graph(dir.path(), INPUT)?;
    let r = Resolver::new(&g)?;
    let p = &g["pages"];
    let before = r.fingerprints("pages", p, &p.src, false)?;
    verified(&before, &before)?;
    assert!(verified(&before, &before.replace("mir-complete", "")).is_err());
    fs::write(p.src.join("lib.rs"), INPUT.replace("wrapping_add(1)", "wrapping_add(2)"))?;
    let after = r.fingerprints("pages", p, &p.src, false)?;
    assert!(verified(&before, &after).is_err());
    Ok(())
}

#[test]
fn moving_the_stage_changes_test_metadata_but_not_the_report() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let source = "#[test] fn smoke() { assert!(1usize < 3); }";
    let g = graph(dir.path(), source)?;
    let r = Resolver::new(&g)?;
    let p = &g["pages"];
    let other = dir.path().join("another-path");
    fs::create_dir(&other)?;
    fs::write(other.join("lib.rs"), source)?;
    let observe = |root: &Path| -> Result<_> {
        let exact = r.fingerprints("pages", p, root, true)?;
        let stable = r.report_fingerprints("pages", p, root, true)?;
        let report = comparison(&exact, &exact, &stable, &stable)?;
        Ok((exact, stable, report))
    };
    let (a, sa, report) = observe(&p.src)?;
    let (b, sb, elsewhere) = observe(&other)?;
    assert_eq!(report, elsewhere);
    assert_eq!(report["remapped_records"], 1);
    // Using just the remapped comparison would miss a changed source path.
    assert!(comparison(&a, &b, &sa, &sb).is_err());
    fs::write(other.join("lib.rs"), source.replace("3", "4"))?;
    let (_, changed, now) = observe(&other)?;
    assert_ne!(report["sha256"], now["sha256"]);
    assert!(comparison(&a, &a, &sa, &changed).is_err());
    assert!(comparison(&a, &a, "locations-complete\nmir-complete\n", "locations-complete\nmir-complete\n").is_err());
    Ok(())
}

#[test]
fn equality_on_a_different_type_does_not_select_a_default() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let body = r#"
        pub trait Data{type Key;}
        pub struct Pair<L:Data,R,O=<L as Data>::Key> where R:Data<Key=O>{pub left:L,pub right:R,pub key:O}
    "#;
    let g = graph(tmp.path(), body)?;
    let r = Resolver::new(&g)?;
    let p = &g["pages"];
    assert!(!candidate(&r.discover("pages", p, &p.src)?));
    Ok(())
}

#[test]
fn defaults_compose_with_a_location_preserving_literal_include() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let base = format!("{INPUT}\n#[cfg(any())] mod unused;\ninclude!(\"data.rs\");");
    let g = graph(tmp.path(), &format!("{base}\npub fn one()->usize{{TABLE[0]}}"))?;
    let p = &g["pages"];
    fs::write(p.src.join("data.rs"), "pub const TABLE:[usize;2]=[1,2];")?;
    fs::write(p.src.join("unused.rs"), "pub const HERE:u32=line!();")?;
    let r = Resolver::new(&g)?;
    let stage = tempfile::tempdir()?;
    let generate = || emit::generate(stage.path(), "pages", p, &BTreeMap::new(), &r);
    let (_, changes) = generate()?;
    let includes = changes.iter().find(|c| c["rule"] == "include literal table").unwrap();
    assert_eq!(includes["retained_coordinates"], true);
    let proof = changes.iter().find(|c| c["rule"] == "associated type defaults").unwrap();
    assert!(proof["unchanged_and_unread"].as_array().unwrap().contains(&json!("unused.rs")));
    // Move a function onto the same line as the include. Neither pass
    // has now checked its location across the whole chain.
    fs::write(p.src.join("lib.rs"), format!("{base} pub fn one()->usize{{TABLE[0]}}"))?;
    let error = generate().unwrap_err();
    ensure!(format!("{error:#}").contains("location-dependent"), "{error:#}");
    Ok(())
}

#[test]
fn incompatible_sources_do_not_acquire_generated_traits() -> Result<()> {
    for (body, message) in [
        (format!("{INPUT}\nmod __bald_assoc_0 {{}}"), "helper collision"),
        (
            INPUT
                .replace("pub struct Row", "#[cfg(not(test))] pub struct Row")
                .replace("pub enum Item", "#[cfg(not(test))] pub enum Item")
                .replace("pub fn read<", "#[cfg(not(test))] pub fn read<")
                .replace("pub fn promote<", "#[cfg(not(test))] pub fn promote<"),
            "differ under cfg(test)",
        ),
        (INPUT.replace("Row<R, O=", "Row<R:Reader, O="), "plain earlier type parameter"),
        (INPUT.replace("as Reader>", "as /* source */ Reader>"), "multiline or commented"),
    ] {
        let tmp = tempfile::tempdir()?;
        let g = graph(tmp.path(), &body)?;
        let p = &g["pages"];
        let r = Resolver::new(&g)?;
        let stage = tempfile::tempdir()?;
        let err = emit::generate(stage.path(), "pages", p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(message), "{message} expected, got {err:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, body);
    }
    Ok(())
}

#[test]
fn unchanged_unread_files_require_both_configurations_and_binary_reads() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let base = "#[cfg(any())] mod other;\n";
    let g = graph(tmp.path(), base)?;
    let r = Resolver::new(&g)?;
    let p = &g["pages"];
    let src = &p.src;
    let lib = src.join("lib.rs");
    fs::write(src.join("other.rs"), "pub const HERE:u32=line!();")?;
    let observe =
        || -> Result<_> { Ok([r.fingerprints("pages", p, src, false)?, r.fingerprints("pages", p, src, true)?]) };
    let check = |a: &[String; 2], b: &[String; 2]| crate::script::check_read_locations(src, src, a, b);
    let idle = observe()?;
    assert_eq!(check(&idle, &idle)?.1, ["other.rs"]);
    let mut incomplete = idle.clone();
    incomplete[1] = incomplete[1].replace("inputs-complete", "");
    assert!(check(&incomplete, &incomplete).is_err());
    for read in [
        "#[cfg(test)] pub const DATA:&[u8]=include_bytes!(\"other.rs\");",
        "pub const DATA:&str=include_str!(\"other.rs\");",
        "#[cfg(test)] mod other;",
    ] {
        fs::write(&lib, format!("{base}{read}"))?;
        let active = observe()?;
        let err = check(&idle, &active).unwrap_err();
        ensure!(err.to_string().contains("inputs changed"), "{err:#}");
        let err = check(&active, &active).unwrap_err();
        ensure!(err.to_string().contains("location-dependent"), "{err:#}");
    }
    Ok(())
}
