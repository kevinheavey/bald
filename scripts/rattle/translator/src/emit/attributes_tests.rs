use super::*;
use crate::graph::Graph;
use serde_json::Value;

#[test]
fn recognize_only_a_matching_root_name() -> Result<()> {
    let attr = r##"#![crate_name=r#"a_b"#]"##;
    let source = format!("\u{feff}//! π package\r\n{attr} pub fn run(){{}}");
    let span = attributes::locate(&source, "a_b")?.unwrap();
    assert_eq!(&source[span], attr);
    assert!(attributes::locate("pub mod p { #![crate_name=\"other\"] }", "a_b")?.is_none());
    for payload in [
        "//! #![crate_name=\"other\"]",
        "macro_rules! name {()=>{#![crate_name=\"other\"]}}",
        "#![cfg_attr(any(),crate_name=\"other\")]",
        "pub const NAME:&str=\"crate_name\";",
    ] {
        assert!(attributes::locate(payload, "a_b")?.is_none());
    }
    for malformed in [
        "#![crate_name = \"a\"]",
        "#![crate_name = concat!(\"a_b\")]",
        "#![crate_name(a_b)]",
        "#![crate_name=\"a_b\"] #![crate_name=\"a_b\"]",
    ] {
        assert!(attributes::locate(malformed, "a_b").is_err());
    }
    Ok(())
}

fn package(root: &Path, text: &str) -> Result<Package> {
    let src = root.join("original").join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2021".into(), target_env: Some("gnu".into()), ..Default::default() })
}

const SAMPLE: &str = r#"//! Keep the same unit in Cargo and in the generated rule.
#![crate_name = "mount_flags"]
macro_rules! flags {
    ( $name:ident { $( $(#[$opt:meta])* $key:ident; )* } ) => {
        pub struct $name;
        impl $name { $( $(#[$opt])* pub const $key:usize = line!() as usize; )* }
    };
}
flags! {
    Kind {
        /// Keep this one.
        #[cfg(target_os="linux")] PRESENT;
        /// Not available on the selected target.
        #[cfg(target_os="netbsd")] ELSEWHERE;
        #[cfg(any())] EMPTY;
        OTHER;
    }
}
macro_rules! platform { ($($m:item)*)=>{ $($m)* }; }
platform! {
    #[cfg(target_os="freebsd")]
    mod wrong_os { pub union Different { pub a:i32,pub b:u32 } }
    pub fn count()->usize{Kind::PRESENT+Kind::OTHER}
}
#[test] fn location(){assert!(count()>0);}
"#;

fn translate(root: &Path, dest: &Path) -> Result<(Graph, String)> {
    let p = package(root, SAMPLE)?;
    let graph = Graph::from([("mount-flags".to_owned(), p)]);
    let r = Resolver::new(&graph)?;
    let (label, changes) = generate(dest, "mount-flags", &graph["mount-flags"], &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|v| v["rule"] == "checked crate attributes").context("missing attribute check")?;
    assert_eq!(report["name"], "mount_flags");
    assert_eq!(report["mir_opt_level"], json!([0, 0]));
    assert_eq!(report["retained_coordinates"], true);
    assert_eq!(report["checked"], json!(["library", "test"]));
    assert_eq!(report["mir_sha256"].as_array().unwrap().len(), 2);
    assert_eq!(report["edits"].as_array().unwrap().len(), 4);
    let after = fs::read_to_string(dest.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    for needle in ["crate_name", "ELSEWHERE", "wrong_os", "EMPTY", "Not available"] {
        assert!(!after.contains(needle), "{after}");
    }
    for keep in ["/// Keep this one.", "PRESENT;", "OTHER;", "pub fn count()"] {
        assert_eq!(after.find(keep), SAMPLE.find(keep), "{after}");
    }
    assert_eq!(fs::read_to_string(graph["mount-flags"].src.join("lib.rs"))?, SAMPLE);
    drop(r);
    Ok((graph, label))
}

#[test]
fn clear_disabled_tokens_in_place_and_preserve_the_enabled_expansion() -> Result<()> {
    let root = tempfile::tempdir()?;
    translate(root.path(), root.path())?;
    Ok(())
}

#[test]
fn keep_test_only_entries_and_detect_an_observable_token_change() -> Result<()> {
    let root = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let good =
        SAMPLE.replace("Not available", "π").replace("        OTHER;", "        #[cfg(test)] TRIAL;\n        OTHER;");
    let p = package(root.path(), &good)?;
    let stage = root.path().join("stage");
    copy(&p.src, &stage)?;
    let result = attributes::apply(&stage, "mount_flags", &p, &r)?.unwrap();
    assert_eq!(result["edits"].as_array().unwrap().len(), 4);
    assert_eq!(result["retained_coordinates"], false);
    assert!(fs::read_to_string(stage.join("lib.rs"))?.contains("TRIAL;"));
    for (i, body) in [
        r#"macro_rules! observe { ($($raw:tt)*)=>{#[cfg(test)] pub const API:&str=stringify!($($raw)*);};}
observe!{#[cfg(any())] INACTIVE;}"#,
        r#"#![crate_name="mount_flags"]
pub const SOURCE:&str=include_str!("lib.rs");"#,
    ]
    .into_iter()
    .enumerate()
    {
        let p = package(root.path(), body)?;
        let stage = root.path().join(i.to_string());
        copy(&p.src, &stage)?;
        let err = attributes::apply(&stage, "mount_flags", &p, &r).unwrap_err();
        let message = format!("{err:#}");
        assert!(message.contains("attribute changes Rust expansion"), "{message}");
        if i == 0 {
            assert!(message.contains("test=true"));
        }
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, body);
    }
    Ok(())
}

#[test]
#[ignore = "requires the Rattle compiler and prebuilt standard library"]
fn run_real_dialect_check_on_the_conditional_items() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = tempfile::tempdir()?;
    let (root, tools) = crate::staging::workspace()?;
    let (graph, label) = translate(tmp.path(), &root)?;
    let name = "mount-flags".to_owned();
    let labels = BTreeMap::from([(name.clone(), label)]);
    crate::probe::run(&root, &tools, &graph, std::slice::from_ref(&name), &labels, out.path())?;
    let probes: Value = serde_json::from_slice(&fs::read(out.path().join("probes.json"))?)?;
    assert_eq!(probes[&name]["stage"], "passed MIR", "{probes}");
    Ok(())
}

#[test]
#[ignore = "uses the real Linux process dependency and its build script"]
fn conditional_platform_api_in_a_release_dependency() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = ["bald-exiting".to_owned()];
    let flags = ["--release".to_owned()];
    let mut graph = crate::graph::load(repo, &roots, false, &flags)?;
    let scripts = crate::script::collect(repo, &mut graph, &roots, false, &flags)?;
    assert_eq!(scripts["successful"], true);
    let p = &graph["nix"];
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    let changes = prepare(&src, "nix", p, &r)?;
    let report = changes.iter().find(|e| e["rule"] == "checked crate attributes").context("missing platform edits")?;
    assert_eq!(report["mir_opt_level"], json!([1, 1]));
    assert_eq!(report["empty_statements"], json!([33, 33]));
    let edits = report["edits"].as_array().unwrap();
    for (file, kind) in [
        ("lib.rs", "Cargo crate name"),
        ("fcntl.rs", "inactive macro entry"),
        ("sys/signal.rs", "inactive macro module"),
        ("sys/memfd.rs", "inactive macro entry"),
    ] {
        assert!(edits.iter().any(|e| e["file"] == file && e["kind"] == kind), "{file} {kind}");
    }
    let fcntl = fs::read_to_string(src.join("fcntl.rs"))?;
    assert!(fcntl.contains("O_APPEND;") && fcntl.contains("O_NOATIME;") && !fcntl.contains("O_ALT_IO;"));
    let event = fs::read_to_string(src.join("sys/signal.rs"))?;
    assert!(!event.contains("pub union __c_anonymous_sigev_un") && event.contains("pub struct SigEvent"));
    assert!(fs::read_to_string(p.src.join("fcntl.rs"))?.contains("O_ALT_IO;"));
    eprintln!("{} checked platform edits", edits.len());
    Ok(())
}

#[test]
fn an_inert_statement_requires_a_parsed_statement_boundary() -> Result<()> {
    let left = "fn f(){let a=8; ; { ; }; return;}";
    let right = "fn f(){let a=8;return;}";
    assert_eq!(attributes::compare_expansion(left, right, true, false)?, 2);
    assert!(attributes::compare_expansion(left, right, false, false).is_err());
    for (original, actual) in [
        ("fn f(){let a=8;}", "fn f(){let a=8}"),
        ("fn f(){call();}", "fn f(){call()}"),
        ("fn f(){mutate!({;};);}", "fn f(){mutate!();}"),
        ("fn f(){\";\";}", "fn f(){\"\";}"),
        ("fn f(){{ drop(1); };}", "fn f(){}"),
        ("fn f(){if a {;};}", "fn f(){}"),
        ("fn f(){}", "fn f(){;}"),
    ] {
        assert!(attributes::compare_expansion(original, actual, true, false).is_err(), "{original}");
    }
    Ok(())
}
