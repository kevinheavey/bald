use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
#[cfg(target_arch="x86_64")]
use core::arch::asm;

pub fn hide(mut x: u64, mut p: *const u8) -> (u64, i32, *const u8) {
unsafe {
    #[cfg(target_arch="x86_64")]
    asm!("/*{0}*/", inout(reg) x);
    let mut y = x as i32;
    asm!("/*{0:e}*/", inout(reg) y);
    asm!("/*{0}*/", inout(reg) p);
    (x, y, p)
}
}
"#;

fn input(root: &Path) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    Ok(Package { src, edition: "2021".into(), ..Default::default() })
}

#[test]
fn only_complete_identity_register_uses() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let generate = |text: &str| {
        fs::write(p.src.join("lib.rs"), text)?;
        emit::generate(tmp.path(), "frozen", &p, &BTreeMap::new(), &r)
    };
    let (label, changes) = generate(SOURCE)?;
    let evidence = changes.iter().find(|v| v["rule"] == "identity register barrier").context("no barrier")?;
    let calls = &evidence["sites"][0]["calls"];
    assert_eq!(calls.as_array().unwrap().len(), 3);
    assert_eq!(calls[0]["bits"], 64);
    assert_eq!(calls[1]["bits"], 32);
    assert_eq!(calls[2]["type"], "*const u8");
    let code = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(code.matches("::core::hint::black_box").count(), 3);
    assert!(!code.contains("asm!") && !code.contains("core::arch"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    for (pattern, other) in [
        ("/*{0:e}*/", "not {0:e}"),
        ("inout(reg) x", "inout(reg) x, options(nostack)"),
        ("inout(reg) x", "inlateout(reg) x"),
        ("inout(reg) p", "inout(reg) p => p"),
        ("use core::arch::asm;", "pub use core::arch::asm;"),
        ("asm!(\"/*{0}*/\", inout(reg) p);", "#[cfg(test)] asm!(\"/*{0}*/\", inout(reg) p);"),
    ] {
        let bad = SOURCE.replace(pattern, other);
        assert_ne!(bad, SOURCE);
        let err = generate(&bad).unwrap_err();
        ensure!(format!("{err:#}").contains("barrier"), "{bad}: {err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_identity_barrier() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "frozen", &p, &BTreeMap::new(), &r)?;
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"
fn main(){
let bytes=[0u8,1,255,23];
let p=bytes[1..].as_ptr();
for x in [0u64,1,2147483648,4294967295,9223372036854775808,u64::MAX]{
    let (a,b,c)=frozen::hide(x,p);
    assert_eq!(a,x);
    assert_eq!(b,x as i32);
    assert_eq!(c,p);
    println!("{a} {b}");
}
}"#,
    )?;
    crate::compare::run_units(&root, &[("frozen".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)
}
