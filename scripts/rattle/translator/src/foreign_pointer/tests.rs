use super::*;
use crate::{emit, graph::Graph, host_archive::module};
use std::{collections::BTreeMap, process::Command};

const EXAMPLE: &str = r#"
pub fn first(input:&[u8])->bool {
    unsafe extern "C" { static INPUT_SLOT: *const u8; }
    let bytes=unsafe{INPUT_SLOT};
    if bytes.is_null() {return false}
    input.first().is_some_and(|&b|b==unsafe{*bytes})
}
"#;
fn package(src: &Path) -> Package {
    Package {
        src: src.to_owned(),
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    }
}

#[test]
fn reject_alternate_symbols_addresses_and_inactive_sites() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let src = &dir.join("src");
    fs::create_dir(src)?;
    let path = src.join("lib.rs");
    let p = package(src);
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    for (bad, why) in [
        (EXAMPLE.replace("static INPUT_SLOT:", r#"#[link_name="OTHER"] static INPUT_SLOT:"#), "C pointer"),
        (EXAMPLE.replace("static INPUT_SLOT:", "static mut INPUT_SLOT:"), "missing C pointer read"),
        (EXAMPLE.replace("unsafe{INPUT_SLOT}", "unsafe{*core::ptr::addr_of!(INPUT_SLOT)}"), "private C block"),
        (EXAMPLE.replace("let bytes", "let mut bytes"), "immutable pointer load"),
        (EXAMPLE.replace("let bytes", "let _other=unsafe{INPUT_SLOT}; let bytes"), "distinct local C pointer"),
        (EXAMPLE.replace("let bytes", "let _ = input.len(); let bytes"), "private C block"),
        (EXAMPLE.replace("unsafe extern \"C\"", "unsafe extern \"C-unwind\""), "private C block"),
        (EXAMPLE.replace("pub fn first", "#[cfg(not(test))] pub fn first"), "missing C pointer read"),
    ] {
        fs::write(&path, &bad)?;
        let reason = stage(src, "sample", &p, &r).unwrap_err();
        assert!(format!("{reason:#}").contains(why), "{bad} expected {why}, got {reason:#}");
        assert!(!dir.join("native.a").try_exists()?);
    }
    fs::write(&path, EXAMPLE)?;
    let mut dev = p.clone();
    dev.profile["debug_assertions"] = json!(true);
    let reason = stage(src, "sample", &dev, &r).unwrap_err();
    assert!(reason.to_string().contains("release profile"));
    Ok(())
}

#[test]
fn check_generated_archive_relocation_and_a_null_pointer() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = &root.join("src");
    fs::create_dir(src)?;
    fs::write(src.join("lib.rs"), EXAMPLE)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = package(src);
    let run = || emit::generate(root, "example", &p, &BTreeMap::new(), &r);
    let (label, edits) = run()?;
    let record = edits.iter().find(|e| e["rule"] == "foreign pointer load").context("missing pointer edit")?;
    assert_eq!(record["symbol"], "INPUT_SLOT");
    assert_eq!(record["kind"], "u8");
    assert_eq!(record["classification"], "foreign");
    let tree = crate::support::checked_package(root, &label, "example")?;
    let native = &record["native"];
    let bytes = fs::read(tree.join("native.a"))?;
    assert_eq!(native["sha256"], digest_bytes(&bytes));
    assert_eq!(native["undefined"], json!(["INPUT_SLOT"]));
    assert_eq!(native["host_sha256"], crate::reports::digest(&tree.join("accessor.rs"))?);
    assert_eq!(native["requires_review"], true);
    let getter = record["accessor"].as_str().unwrap();
    let object = module(&bytes, &[getter])?;
    assert!(host::inspect(object, getter, "OTHER").is_err());
    assert!(host::inspect(object, "OTHER", "INPUT_SLOT").is_err());
    let mut edited = object.to_vec();
    let pos = edited.windows(4).position(|b| b == [0x48, 0x8b, 0x00, 0xc3]).context("missing load")?;
    edited[pos + 1] = 0x89;
    assert!(host::inspect(&edited, getter, "INPUT_SLOT").is_err());
    let build = fs::read_to_string(tree.join("BUILD.bazel"))?;
    assert!(build.contains(&format!("cc_deps = [\":native_{}\"]", digest_bytes(&bytes))));
    assert!(build.contains(&crate::reports::digest(&tree.join("native.json"))?));
    let staged = fs::read_to_string(tree.join("src/lib.rs"))?;
    assert!(!staged.contains("INPUT_SLOT"));
    assert!(staged.contains(&format!("let bytes=unsafe{{{getter}()}};")));
    assert_eq!((label, edits), run()?);
    // Use two independent programs. In both processes the C slot is
    // initialized before use and immutable for its whole lifetime.
    let driver = r#"
#[repr(transparent)] struct Slot(*const u8);
unsafe impl Sync for Slot {}
#[unsafe(no_mangle)] static INPUT_SLOT:Slot=Slot(
    if cfg!(present){&raw const BYTE}else{core::ptr::null()}
);
static BYTE:u8=0xfe;
fn main(){
    assert_eq!(first(&[0xfe]), cfg!(present));
    assert!(!first(&[0xff]));
    assert!(!first(&[]));
}
"#;
    fs::write(root.join("control.rs"), staged + driver)?;
    let (program, _) = crate::host_archive::compiler(root)?;
    for config in ["present", "absent"] {
        crate::host_archive::run(
            Command::new(&program)
                .current_dir(root)
                .args(["--edition=2024", "-Copt-level=3", "--cfg", config, "control.rs", "-o", "run"])
                .arg(format!("-Clink-arg={}", tree.join("native.a").display())),
        )?;
        crate::host_archive::run(Command::new(root.join("run")).current_dir(root))?;
    }
    Ok(())
}

#[test]
#[ignore = "requires the locked Bald release dependencies"]
fn native_argument_name() -> Result<()> {
    use crate::graph;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "bald-native-argv";
    let flags = ["--release", "--lib"].map(String::from);
    let mut g = graph::load(repo, &[name.into()], false, &flags)?;
    let selected = graph::closure(&g, &[name.into()])?;
    g.retain(|k, _| selected.contains(k));
    crate::script::collect(repo, &mut g, &[name.into()], false, &flags)?;
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    let p = &g[name];
    emit::copy(&p.src, &src)?;
    let r = Resolver::new(&g)?;
    let (_, _, edit) = stage(&src, &graph::ident(name), p, &r)?;
    assert_eq!(edit["symbol"], "program_invocation_name");
    assert_eq!(edit["kind"], "i8");
    let getter = edit["accessor"].as_str().unwrap();
    let expected = fs::read_to_string(p.src.join("lib.rs"))?
        .replace("static program_invocation_name:", &format!("fn {getter}() ->"))
        .replace("unsafe { program_invocation_name }", &format!("unsafe {{ {getter}() }}"));
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, expected);
    Ok(())
}
