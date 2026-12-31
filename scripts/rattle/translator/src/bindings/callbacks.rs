//! Callback types are part of the foreign function or record ABI.
use super::tests::package;
use super::*;
use std::process::Command;

#[test]
fn callback_inventory_retains_the_whole_signature() -> Result<()> {
    let runtime = Runtime::load()?;
    let method = "unsafe extern \"C\" fn(*const i8,*mut u32) -> i32";
    let wrap = format!("::core::option::Option<{method}>");
    let parse = |ty: &str| {
        let row = format!(
            "record\t\tSlot\t24\t8\ta:u32:0,handler:{ty}:8,b:u8:16\nfunction\t\tqsort\t*mut i8,usize,usize,{ty}\t()\ncomplete\tapi"
        );
        let mut request = Request::new();
        demand(&mut request, &runtime, "api", &row, &Bodies::default())?;
        Ok::<_, anyhow::Error>(request)
    };
    let plain = parse(method)?;
    let optional = parse(&wrap)?;
    for changed in [
        plain,
        parse(&wrap.replace("unsafe ", ""))?,
        parse(&wrap.replace("*mut u32", "*const u32"))?,
        parse(&wrap.replace("i32", "u32"))?,
    ] {
        assert!(Catalog::new([&optional, &changed]).is_err());
    }
    let text = render(&Catalog::new([&optional])?.items, View::Rust)?;
    assert!(text.contains(&format!("handler: {wrap},")) && text.contains(&format!("v3: {wrap}")));
    for invalid in [
        wrap.replace("::core::option::Option", "Maybe"),
        wrap.replace("extern \"C\" ", ""),
        wrap.replace("\"C\"", "\"C-unwind\""),
        wrap.replace("*mut u32", "..."),
        wrap.replace("*mut u32", "&mut i32"),
        wrap.replace("i32", "i128"),
        wrap.replace("i32", "crate::Slot"),
        wrap.replace("*mut u32", "unsafe extern \"C\" fn() -> i32"),
        wrap.replace("fn(", "fn(("),
        wrap.replace(" -> ", ") -> "),
        wrap.replace(",*", ",,*"),
        wrap.replace("i32>", "i32>>"),
    ] {
        assert!(parse(&invalid).is_err(), "{invalid}");
    }
    Ok(())
}

#[test]
fn callback_inputs_must_use_checked_record_pointers() -> Result<()> {
    let runtime = Runtime::load()?;
    let record = "record\t\tEntry\t16\t8\tkey:u64:0,value:u32:8";
    let arg = "::core::option::Option<unsafe extern \"C\" fn(*mut crate::Entry,usize,*mut ::core::ffi::c_void) -> i32>";
    let rows = format!("{record}\nfunction\t\tdl_iterate_phdr\t{arg},*mut ::core::ffi::c_void\ti32\ncomplete\tapi");
    let parse = |s: &str| {
        let mut out = Request::new();
        demand(&mut out, &runtime, "api", s, &Bodies::default())?;
        Ok::<_, anyhow::Error>(out)
    };
    let original = parse(&rows)?;
    let text = render(&Catalog::new([&original])?.items, View::Rust)?;
    assert!(text.contains(arg));
    let changed = parse(&rows.replace("*mut crate::Entry", "*const crate::Entry"))?;
    assert!(Catalog::new([&original, &changed]).is_err());
    for broken in [
        rows.replace(record, ""),
        rows.replace("*mut crate::Entry", "crate::Entry"),
        rows.replace("*mut crate::Entry", "&mut crate::Entry"),
        rows.replace("*mut crate::Entry", "*mut crate::Other"),
        rows.replace(" -> i32>", " -> crate::Entry>"),
        rows.replace("extern \"C\"", "extern \"C-unwind\""),
        rows.replace("value:u32:8", "value:u32:4"),
    ] {
        assert!(parse(&broken).is_err(), "{broken}");
    }
    Ok(())
}

#[test]
fn fixed_callback_in_a_variadic_api_and_unsupported_abis() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let api = package(
        root,
        "api",
        r#"
        use core::ffi::c_void;
        unsafe extern "C"{
            pub fn clone(cb:extern "C" fn(*mut c_void)->i32,p:*mut c_void,flags:i32,arg:*mut c_void,...)->i32;
            pub fn atexit(cb:fn())->i32;
            pub fn fork(cb:extern "C-unwind" fn())->i32;
            pub fn execv(cb:unsafe extern "C" fn(i32,...))->i32;
            pub fn signal(cb:extern "C" fn(&i32))->i32;
            pub fn getpid(cb:extern "C" fn()->i128)->i32;
        }
    "#,
        true,
    )?;
    // This is a compile-only check. No child or alternate stack is used.
    let client = r#"
        use core::ffi::c_void;
        pub unsafe fn call(cb:extern "C" fn(*mut c_void)->i32,p:*mut c_void,flags:i32,arg:*mut c_void)->i32{
            unsafe{platform_bits::clone(cb,p,flags,arg)}
        }
    "#;
    let mut graph =
        Graph::from([("platform_bits".into(), api), ("client".into(), package(root, "client", client, false)?)]);
    for (symbol, ty) in [
        ("atexit", "fn()"),
        ("fork", "extern \"C-unwind\" fn()"),
        ("execv", "unsafe extern \"C\" fn(i32,...)"),
        ("signal", "extern \"C\" fn(&i32)"),
        ("getpid", "extern \"C\" fn()->i128"),
    ] {
        let text = format!("pub fn go(cb:{ty})->i32{{unsafe{{platform_bits::{symbol}(cb)}}}}");
        graph.insert(symbol.into(), package(root, symbol, &text, false)?);
    }
    let r = Resolver::new(&graph)?;
    let p =
        project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?.context("missing fixed callback")?;
    assert_eq!(p.allowed, BTreeSet::from(["client".to_owned()]), "{:?}", p.refused);
    for symbol in ["atexit", "fork", "execv", "signal", "getpid"] {
        assert!(p.refused[symbol].contains(&format!("platform_bits::{symbol}")), "{:?}", p.refused);
    }
    let decl = &p.report["bindings"]["declarations"]["clone"];
    assert_eq!(decl["variadic"]["fixed"], 4);
    assert_eq!(decl["variadic"]["promoted"], json!([]));
    assert!(decl["item"].as_str().unwrap().contains("extern \"C\" fn(*mut ::core::ffi::c_void) -> i32"));
    Ok(())
}

// This fixture uses the installed C definitions as a separate ABI check.
// None of the type names or target offsets are used to generate bindings.
fn check_loader_layout(dir: &Path, declarations: &Value) -> Result<()> {
    let c = dir.join("loader_layout.c");
    fs::write(&c, include_str!("../../fixtures/reach/loader_layout.c"))?;
    let check =
        Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only"]).arg(c).output()?;
    ensure!(check.status.success(), "local loader ABI differs: {}", String::from_utf8_lossy(&check.stderr));
    let fields = |name: &str, size: usize, slots: &[(&str, &str, usize)]| {
        let record = &declarations[name]["layout"];
        assert_eq!(record["size"], size);
        assert_eq!(record["alignment"], 8);
        assert_eq!(record["fields"].as_array().unwrap().len(), slots.len());
        for (i, &(field, ty, offset)) in slots.iter().enumerate() {
            assert_eq!(record["fields"][i], json!({"field":field,"offset":offset,"type":ty}), "{name}.{field}");
        }
    };
    fields(
        "dl_phdr_info",
        64,
        &[
            ("dlpi_addr", "u64", 0),
            ("dlpi_name", "*const i8", 8),
            ("dlpi_phdr", "*const crate::Elf64_Phdr", 16),
            ("dlpi_phnum", "u16", 24),
            ("dlpi_adds", "u64", 32),
            ("dlpi_subs", "u64", 40),
            ("dlpi_tls_modid", "usize", 48),
            ("dlpi_tls_data", "*mut ::core::ffi::c_void", 56),
        ],
    );
    fields(
        "Elf64_Phdr",
        56,
        &[
            ("p_type", "u32", 0),
            ("p_flags", "u32", 4),
            ("p_offset", "u64", 8),
            ("p_vaddr", "u64", 16),
            ("p_paddr", "u64", 24),
            ("p_filesz", "u64", 32),
            ("p_memsz", "u64", 40),
            ("p_align", "u64", 48),
        ],
    );
    assert!(declarations["dl_iterate_phdr"]["item"].as_str().unwrap().contains(
        r#"::core::option::Option<unsafe extern "C" fn(*mut crate::dl_phdr_info,usize,*mut ::core::ffi::c_void) -> i32>"#));
    Ok(())
}

#[test]
#[ignore = "locked Linux libc graph and Rattle with Bazel"]
fn call_and_store_callbacks_through_the_c_runtime() -> Result<()> {
    const CLIENT: &str = include_str!("../../fixtures/reach/callback_records.rs");
    let system = records::locked_libc()?;
    let tmp = tempfile::tempdir()?;
    let rust = records::control(tmp.path(), &system, CLIENT)?;
    let graph = records::case(tmp.path(), system, CLIENT)?;
    let (root, _tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let p = project(&root, &graph, &crate::graph::order(&graph), &r, "libc")?.context("missing C callbacks")?;
    let name = "system_records";
    assert!(p.allowed.contains(name), "{:?}", p.refused);
    let declarations = &p.report["bindings"]["declarations"];
    check_loader_layout(tmp.path(), declarations)?;
    let info = &declarations["type::sigaction"]["layout"];
    assert_eq!(info["size"], 152);
    assert_eq!(info["alignment"], 8);
    assert_eq!(
        info["fields"][3],
        json!({"field":"sa_restorer","offset":144,
        "type":"::core::option::Option<extern \"C\" fn() -> ()>"})
    );
    let compare = "::core::option::Option<unsafe extern \"C\" fn(*const ::core::ffi::c_void,*const ::core::ffi::c_void";
    for symbol in ["bsearch", "qsort_r"] {
        assert!(declarations[symbol]["item"].as_str().unwrap().contains(compare));
    }
    assert!(declarations["pthread_once"]["item"].as_str().unwrap().contains("extern \"C\" fn() -> ()"));
    let mut labels = BTreeMap::from([("libc".into(), p.label.clone())]);
    let bindings = BTreeMap::from([("libc".into(), p)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let (label, changes) = crate::emit::generate_checked(&root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
    let (_stage, image) = records::build(&root, &label)?;
    for _ in 0..2 {
        for program in [&rust, &image] {
            let output = Command::new(program).output()?;
            ensure!(
                output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
                "foreign callback failed in {program:?}: {output:?}"
            );
        }
    }
    labels.insert(name.into(), label);
    bindings["libc"].verify(&root, &graph, &labels, &BTreeMap::from([(name.into(), changes)]), &r, "libc")?;
    Ok(())
}
