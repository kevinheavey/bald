use super::*;
use crate::graph::Graph;

fn stage(text: &str, env: &str) -> Result<(String, Value)> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("user/src");
    fs::create_dir_all(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, text)?;
    let p = Package {
        edition: "2024".into(),
        target_env: Some(env.into()),
        src: root.join("original"),
        ..Default::default()
    };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let rows = r.discover("user", &p, &src)?;
    if !candidate(&rows) {
        return Ok((text.to_owned(), Value::Null));
    }
    let (label, proof) = apply(root, &src, "user", &p, &r, &rows)?;
    assert_eq!(crate::support::dependency(root, src.parent().unwrap(), MANIFEST, NAME)?, Some(label.clone()));
    let path = root.join(label.trim_start_matches("//"));
    assert_eq!(
        proof["support"]["archive"]["symbols"][native::SYMBOL]["llvm_memory"],
        "store volatile i8 %value, ptr %dst, align 1"
    );
    let archive = path.join("native.a");
    fs::write(archive, b"changed")?;
    assert!(crate::support::dependency(root, src.parent().unwrap(), MANIFEST, NAME).is_err());
    Ok((fs::read_to_string(file)?, proof))
}

const STORE: &str = r#"#![deny(unused_imports)]
use std::ptr::write_volatile as touch;
pub unsafe fn update(p:*mut u8,n:u8) {
    unsafe {
        p.write_volatile(n);
        touch(p.add(4),n);
        std::ptr::write_volatile(p.add(7),0);
        ((p as usize + 4096) as *mut u8).write_volatile(0);
    }
}
"#;

#[test]
#[ignore = "requires the pinned rustc and LLVM tools"]
fn direct_calls_keep_their_rust_definitions() -> Result<()> {
    let (after, proof) = stage(STORE, "gnu")?;
    assert_eq!(proof["sites"].as_array().unwrap().len(), 4);
    assert_eq!(proof["rust_mir_sha256"].as_array().unwrap().len(), 2);
    assert!(!after.contains("touch"));
    assert_eq!(after.matches(METHOD).count(), 2);
    assert_eq!(after.matches(FUNCTION).count(), 2);
    assert!(after.contains(&format!("{FUNCTION}(p.add(4),n)")));
    assert!(after.contains(&format!("{METHOD}(p, n)")));
    Ok(())
}

#[test]
fn no_match_for_other_stores_or_local_items() -> Result<()> {
    let code = r#"trait Fake { unsafe fn write_volatile(self, n:u8); }
impl Fake for u8 { unsafe fn write_volatile(self,_:u8){} }
fn write_volatile(_: *mut u8,_:u8){}
pub unsafe fn update<T>(p:*mut T,t:T,q:*mut u32,r:*mut u8) {
    unsafe {
        std::ptr::write_volatile(p,t);
        q.write_volatile(0);
        write_volatile(r,9);
        1u8.write_volatile(8);
    }
}
"#;
    assert_eq!(stage(code, "gnu")?, (code.to_owned(), Value::Null));
    Ok(())
}

#[test]
fn refuse_adjusted_or_unmatched_sites() -> Result<()> {
    for (body, reason) in [
        ("let _f=std::ptr::write_volatile::<u8>;", "expected direct"),
        ("std::ptr::write_volatile(&mut *p,1);", "expected direct"),
        ("macro_rules! poke {() => {p.write_volatile(1)}} poke!();", "expected direct"),
        ("#[cfg(not(test))] p.write_volatile(1);", "change under"),
        ("p./*note*/write_volatile(1);", "commented"),
        ("std::ptr::write_volatile::<u8>(p,1);", "without macros"),
        ("let rt_byte_store=0; p.write_volatile(1);", "helper name collision"),
    ] {
        let code = format!("pub unsafe fn poke(p:*mut u8){{unsafe{{ {body} }}}}");
        let err = stage(&code, "gnu").unwrap_err();
        assert!(format!("{err:#}").contains(reason), "{code}: {err:#}");
    }
    assert!(stage(STORE, "musl").unwrap_err().to_string().contains("GNU/Linux"));
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle, LLVM and Bazel"]
fn link_and_run_both_volatile_call_forms() -> Result<()> {
    use crate::compare::{fixture, run_units};
    use object::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
    let (root, _) = crate::staging::workspace()?;
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let src = dir.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), STORE)?;
    let p = Package { edition: "2024".into(), target_env: Some("gnu".into()), src, ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, edits) = crate::emit::generate(&root, "page_touch", &p, &BTreeMap::new(), &r)?;
    assert_eq!(edits.iter().filter(|v| v["rule"] == "volatile byte store").count(), 1);
    let main = r#"
fn main(){
    let mut bytes=vec![165u8;8193];
    for raw in 0..256 {
        let value=raw as u8;
        unsafe { page_touch::update(bytes.as_mut_ptr().add(4096),value); }
        for index in 0..bytes.len() {
            let expected = match index {
                4096 | 4100 => value,
                4103 | 8192 => 0,
                _ => 165,
            };
            assert_eq!(bytes[index],expected);
        }
        if matches!(value,0 | 1 | 127 | 128 | 254 | 255){
            println!("{} {} {}", bytes[4096], bytes[4100], bytes[8192]);
        }
    }
}
"#;
    let expected = b"0 0 0\n1 1 0\n127 127 0\n128 128 0\n254 254 0\n255 255 0\n";
    fixture::rust_client(dir, &p.src.join("lib.rs"), "page_touch", main, expected)?;
    let err = run_units(&root, &[("page_touch".into(), &p, &label)], &dir.join("main.rs"), Default::default(), dir, &r)
        .unwrap_err();
    assert!(err.to_string().contains("explicit ABI and contract review"), "{err:#}");
    let report: Value = serde_json::from_slice(&fs::read(dir.join("comparison.json"))?)?;
    assert_eq!(report["blocked"]["unit"], "page_touch");
    assert!(report["units"]["page_touch"]["byte_store_library"].is_string());
    assert_eq!(report["matched"], false);
    fixture::linked_client(&root, &label, main, expected, "cc_deps=[],", |image| {
        let bytes = fs::read(image)?;
        let elf = ElfFile64::<object::LittleEndian>::parse(&*bytes)?;
        let sym = elf.symbol_by_name(native::SYMBOL).context("missing linked volatile store")?;
        let section = elf.section_by_index(sym.section_index().context("undefined volatile store")?)?;
        let body = section.data_range(sym.address(), sym.size())?.context("missing function body")?;
        assert_eq!(body, [0x40, 0x88, 0x37, 0xc3]);
        Ok(())
    })
}
