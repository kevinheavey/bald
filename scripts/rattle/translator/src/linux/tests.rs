use super::*;
use crate::{emit, graph::Graph};
use object::{Object, ObjectSection, read::archive::ArchiveFile};

const SOURCE: &str = r#"
use core::arch::asm;
pub unsafe fn number(nr: *mut u8)->*mut u8 {
    let out;
    unsafe {
        asm!("syscall",inlateout("rax") nr => out,lateout("rcx") _,lateout("r11") _,options(nostack,preserves_flags,readonly));
    }
    out
}
pub unsafe fn four(nr:*mut u8, a:*mut u8, b:*mut u8, c:*mut u8, d:*mut u8)->*mut u8 {
    let out;
    unsafe {
        asm!("syscall",inlateout("rax") nr => out,in("rdi") a,in("rsi") b,
            in("rdx") c,in("r10") d, lateout("rcx") _,lateout("r11") _,options(nostack,preserves_flags));
    }
    out
}
pub unsafe fn stop(nr:*mut u8,code:*mut u8)->! {
    unsafe {asm!("syscall","ud2",in("rax") nr,in("rdi") code,options(nostack,noreturn))}
}
"#;

fn fixture(root: &Path, source: &str) -> Result<Graph> {
    let src = root.join("fixture/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Graph::from([("registers".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

#[test]
fn private_binding_checked_against_original_and_real_object() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = fixture(root, SOURCE)?;
    let resolver = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "registers", &graph["registers"], &BTreeMap::new(), &resolver)?;
    let dir = root.join(label.trim_start_matches("//"));
    assert_eq!(fs::read_to_string(dir.join("src/lib.rs"))?, SOURCE.replace("core::arch", "::rt_linux"));
    let libs = crate::support::libraries(root, &dir)?;
    assert_eq!(libs.len(), 1);
    let lib = &libs[0];
    assert_eq!(lib.name, NAME);
    let note = edits.iter().find(|e| e["rule"] == "Linux register system calls").context("no Linux evidence")?;
    assert_eq!(note["classification"], "foreign");
    assert_eq!(note["files"][0]["calls"].as_array().unwrap().len(), 3);
    assert_eq!(note["files"][0]["calls"][1]["symbol"], "bald_linux_rw4");
    assert_eq!(note["archive"]["definitions"].as_object().unwrap().len(), 14);
    let helper = root.join(lib.label.trim_start_matches("//"));
    let data = fs::read(helper.join("native.a"))?;
    let mut member = ArchiveFile::parse(&*data)?.members().next().context("empty archive")??.data(&*data)?.to_vec();
    assert_eq!(native::code(&member, true)?, note["archive"]["symbols"]);
    let object = object::File::parse(&*member)?;
    let start = object.section_by_name(".text.bald_linux_rw4").unwrap().file_range().unwrap().0 as usize;
    member[start + 5] ^= 1;
    assert!(native::code(&member, true).is_err());
    let (rebuilt, proof) = native::publish(root)?;
    assert_eq!(lib.label, rebuilt);
    assert_eq!(note["archive"], proof);
    Ok(())
}

#[test]
fn refusal_of_different_registers_clobbers_and_effects() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = fixture(root, SOURCE)?;
    let p = &graph["registers"];
    let r = Resolver::new(&graph)?;
    let records = || r.discover_mode("registers", p, &p.src, false);
    let baseline = records()?;
    let original = inventory(&p.src, &baseline)?;
    for (old, new) in [
        ("\"r10\"", "\"r8\""),
        ("lateout(\"r11\") _,", ""),
        ("preserves_flags,readonly", "preserves_flags"),
        ("\"syscall\",\"ud2\"", "\"syscall\",\"nop\""),
        ("syscall", "nop"),
        ("*mut u8", "usize"),
        ("use core::arch", "pub use core::arch"),
    ] {
        assert!(SOURCE.contains(old));
        fs::write(p.src.join("lib.rs"), SOURCE.replace(old, new))?;
        let facts = records()?;
        assert!(inventory(&p.src, &facts).is_err(), "admitted {new}: {facts}");
    }
    // Register aliases can have the same target identity in the compiler.
    // They must still agree with the source syntax of the generated macro.
    fs::write(p.src.join("lib.rs"), SOURCE.replace("rax", "eax"))?;
    assert!(rewrite(&p.src, original).is_err());
    assert!(inventory(&p.src, &baseline.repeat(2)).is_err());
    assert!(!candidate("linux_asm\tfile:4\tro\t0\n"));
    Ok(())
}

#[test]
fn reject_test_only_change_of_call_inventory() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = fixture(root, &SOURCE.replace("pub unsafe fn four", "#[cfg(test)] pub unsafe fn four"))?;
    let r = Resolver::new(&graph)?;
    let p = &graph["registers"];
    assert!(apply(root, &p.src, "registers", p, &r).unwrap_err().to_string().contains("differs under cfg(test)"));
    assert!(!p.src.parent().unwrap().join(MANIFEST).exists());
    Ok(())
}
