use super::*;

pub(super) fn package(root: &Path, name: &str, text: &str, external: bool) -> Result<Package> {
    let src = root.join(name).join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    let mut p = Package { src, external, edition: "2024".into(), target_env: Some("gnu".into()), ..Default::default() };
    if !external {
        p.deps.insert("platform_bits".to_owned());
    }
    Ok(p)
}

const SYSTEM: &str = r#"
mod details {
    pub const MARK:i32=-17;
    unsafe extern "C" {
        pub fn memchr(p:*const core::ffi::c_void,c:i32,n:usize)->*mut core::ffi::c_void;
        pub fn getpid()->i32;
        #[link_name="getpid"]
        pub fn renamed()->i32;
        pub fn printf(format:*const i8,...)->i32;
        pub fn no_such_c_symbol()->i32;
    }
    pub fn wrapping(value:i32)->i32{value.wrapping_add(1)}
}
pub use details::*;
"#;
const FIND: &str = r#"
use platform_bits as system;
pub unsafe fn f(p:*const u8,n:usize)->*mut u8{
    unsafe {system::memchr(p.cast(),system::MARK,n)}.cast()
}
"#;

#[test]
fn exact_calls_and_constants_are_extracted_per_consumer() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let mut g = Graph::new();
    g.insert("platform_bits".into(), package(root, "api", SYSTEM, true)?);
    for (name, body) in [
        ("search", FIND),
        ("current", "pub fn f()->i32{unsafe{platform_bits::getpid()}}"),
        ("linked", "pub fn f()->i32{unsafe{platform_bits::renamed()}}"),
        ("saved", "pub fn f()->usize{platform_bits::getpid as usize}"),
        ("floating", r#"pub fn f()->i32{unsafe{platform_bits::printf(c"%f".as_ptr(),0.5f64)}}"#),
        ("wrapper", "pub fn f()->i32{platform_bits::wrapping(7)}"),
        ("reexport", "pub use platform_bits::*; pub fn f()->i32{wrapping(wrapping(unsafe{getpid()}))}"),
        ("expose", "pub extern crate platform_bits as bits; pub fn f()->i32{unsafe{bits::getpid()}}"),
        ("nested", "pub mod api{pub use platform_bits::getpid as id;} pub fn f()->i32{unsafe{api::id()}}"),
        (
            "unobserved",
            "pub mod api{pub use platform_bits::memchr as find;} pub fn f()->i32{unsafe{platform_bits::getpid()}}",
        ),
        ("unknown", "pub fn f()->i32{unsafe{platform_bits::no_such_c_symbol()}}"),
        (
            "test_uses_rust",
            "pub fn f()->i32{unsafe{platform_bits::getpid()}} #[cfg(test)] fn rust()->i32{platform_bits::wrapping(2)}",
        ),
    ] {
        g.insert(name.into(), package(root, name, body, false)?);
    }
    let r = Resolver::new(&g)?;
    let order = crate::graph::order(&g);
    let out = project(root, &g, &order, &r, "platform_bits")?.unwrap();
    assert_eq!(out.allowed, BTreeSet::from(["search".into(), "current".into(), "nested".into()]), "{:?}", out.refused);
    assert_eq!(out.refused.len(), 9);
    for name in ["reexport", "expose", "unobserved"] {
        assert!(out.refused[name].contains("public re-export"), "{:?}", out.refused);
    }
    assert!(out.refused["reexport"].contains("2 distinct reasons"), "{:?}", out.refused);
    assert!(out.refused["reexport"].contains("wrapping"), "{:?}", out.refused);
    assert!(!out.refused["expose"].contains("wrapping"));
    for name in ["linked", "floating", "wrapper", "test_uses_rust", "saved"] {
        assert!(out.refused[name].contains("more than C declarations"), "{:?}", out.refused);
    }
    assert!(out.refused["unknown"].contains("no public default GNU C function"));
    let dir = root.join(out.label.trim_start_matches("//"));
    let text = fs::read_to_string(dir.join("src/lib.rs"))?;
    let manifest: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
    assert_eq!(manifest, out.report["bindings"]);
    assert_eq!(manifest["consumers"]["search"]["uses"], json!(["MARK", "memchr"]));
    assert_eq!(manifest["consumers"]["current"]["uses"], json!(["getpid"]));
    assert!(text.contains("pub const MARK: i32 = -17;") && text.contains("mod details {"));
    assert!(!text.contains("wrapping") && !text.contains("printf") && !text.contains("renamed"));
    let build = fs::read_to_string(dir.join("BUILD.bazel"))?;
    assert!(build.contains("cc_deps = []") && !build.contains("axioms"));
    let mut labels = BTreeMap::from([("platform_bits".to_owned(), out.label.clone())]);
    out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits")?;
    let changed = |relative: &str, value: &[u8]| -> Result<()> {
        let file = dir.join(relative);
        let before = fs::read(&file)?;
        fs::write(&file, value)?;
        assert!(out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits").is_err());
        fs::write(&file, before)?;
        Ok(())
    };
    changed(MANIFEST, &serde_json::to_vec(&json!({"runtime_sha256":"new"}))?)?;
    changed("src/lib.rs", text.replace("-17;", "-18;").as_bytes())?;
    changed("BUILD.bazel", build.replace("cc_deps = []", "cc_deps = [\":unverified\"]").as_bytes())?;
    for name in ["platform_bits", "current", "search", "nested"] {
        let input = g[name].src.join("lib.rs");
        let contents = fs::read(&input)?;
        fs::write(&input, "")?;
        assert!(out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits").is_err());
        fs::write(input, contents)?;
    }
    out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits")?;
    labels.insert("linked".into(), out.label.clone());
    assert!(out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits").is_err());
    // The types on either side of the call are inferred. A compile-only
    // check accepts this declaration with the wrong pointee type.
    let alt = root.join("wrong.rs");
    let meta = root.join("libplatform_bits.rmeta");
    fs::write(&alt, text.replace("*const ::core::ffi::c_void", "*const i8"))?;
    r.binding_metadata("platform_bits", &alt, &meta)?;
    let error = r.check_bindings("search", &g["search"], "platform_bits", &meta, false, View::Rust).unwrap_err();
    assert!(format!("{error:#}").contains("resolved declarations changed"), "{error:#}");
    // Keep the declaration kind and name but vary its constant value.
    fs::write(&alt, text.replace("-17;", "-18;"))?;
    r.binding_metadata("platform_bits", &alt, &meta)?;
    assert!(r.check_bindings("search", &g["search"], "platform_bits", &meta, false, View::Rust).is_err());
    Ok(())
}

#[test]
fn check_variadic_calls_against_both_declarations() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = Graph::from([("platform_bits".into(), package(root, "api", SYSTEM, true)?)]);
    for (name, body) in [
        (
            "words",
            r#"pub fn log(n:i32,s:*const i8)->i32 {
            unsafe {platform_bits::printf(c"%d %s %lu".as_ptr(),n,s,42usize)}
        }"#,
        ),
        (
            "another",
            r#"use platform_bits::printf as write;
            pub fn log(s:*const i8)->i32 {unsafe {write(c"%d %s %lu".as_ptr(),1,s,0usize)}}"#,
        ),
        ("escape", "pub fn f()->usize {platform_bits::printf as usize}"),
        (
            "indirect",
            r#"pub fn f()->i32 {
            let p=platform_bits::printf; unsafe{p(c"%d".as_ptr(),1)}
        }"#,
        ),
    ] {
        g.insert(name.into(), package(root, name, body, false)?);
    }
    let r = Resolver::new(&g)?;
    let out = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing variadic import")?;
    assert_eq!(out.allowed, BTreeSet::from(["words".into(), "another".into()]), "{:?}", out.refused);
    for denied in ["escape", "indirect"] {
        assert!(out.refused[denied].contains("more than C declarations"), "{:?}", out.refused);
    }
    let dir = root.join(out.label.trim_start_matches("//"));
    let fixed = fs::read_to_string(dir.join("src/lib.rt"))?;
    let rust = fs::read_to_string(dir.join("rust/lib.rs"))?;
    assert!(!dir.join("src/lib.rs").exists());
    assert!(fixed.starts_with("#![dialect(Rust)]\n") && !fixed.contains("..."));
    assert!(fixed.contains("pub fn printf(v0: *const i8, v1: i32, v2: *const i8, v3: usize) -> i32;"));
    assert!(rust.contains("pub fn printf(v0: *const i8, ...) -> i32;"));
    assert_eq!(
        out.report["bindings"]["declarations"]["printf"]["variadic"]["promoted"],
        json!(["i32", "*const i8", "usize"])
    );
    let labels = BTreeMap::from([("platform_bits".to_owned(), out.label.clone())]);
    out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits")?;
    // A smaller fixed call may still compile if rustc inserts a
    // coercion. Demand the exact type from the original call.
    let alt = root.join("wrong.rs");
    let meta = root.join("libplatform_bits.rmeta");
    fs::write(&alt, fixed.split_once('\n').unwrap().1.replace("v1: i32", "v1: u32"))?;
    r.binding_metadata("platform_bits", &alt, &meta)?;
    let error = r.check_bindings("another", &g["another"], "platform_bits", &meta, false, View::Rattle).unwrap_err();
    assert!(format!("{error:#}").contains("resolved declarations changed"), "{error:#}");
    Ok(())
}

#[test]
fn variadic_imports_select_real_symbols_at_individual_calls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = Graph::from([("platform_bits".into(), package(root, "api", SYSTEM, true)?)]);
    for (name, body) in [
        ("zero", r#"pub fn do_it()->i32{unsafe{platform_bits::printf(c"a".as_ptr())}}"#),
        ("one", r#"pub fn do_it()->i32{unsafe{platform_bits::printf(c"%u".as_ptr(),4u32)}}"#),
        (
            "different_tests",
            r#"pub fn f()->i32{unsafe{platform_bits::printf(c"%d".as_ptr(),42i32)}}
            #[test]fn check(){unsafe{platform_bits::printf(c"%u".as_ptr(),42u32);}}"#,
        ),
        (
            "multiple",
            r#"mod other { pub fn printf(_:i32){} }
pub fn f()->i32{unsafe{
    platform_bits::printf(c"".as_ptr());
    other::printf(1);
    platform_bits::printf(c"%d".as_ptr(),42i32)
}}"#,
        ),
        (
            "expanded",
            r#"macro_rules! call { () => {platform_bits::printf(c"%u".as_ptr(),99u32)} }
            pub fn run()->i32{unsafe {call!()}}"#,
        ),
        (
            "renamed",
            r#"#![deny(unused_imports)]
use platform_bits::printf as log;
            pub fn run()->i32{unsafe{log(c"%d".as_ptr(),1i32)}}"#,
        ),
        ("other", "pub fn here()->i32{unsafe{platform_bits::getpid()}}"),
    ] {
        g.insert(name.into(), package(root, name, body, false)?);
    }
    let r = Resolver::new(&g)?;
    let out = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing independent call")?;
    let names = ["zero", "one", "other", "multiple", "different_tests", "renamed"];
    assert_eq!(out.allowed, names.iter().map(|s| s.to_string()).collect(), "{:?}", out.refused);
    assert!(out.refused["expanded"].contains("requires a direct source path"), "{:?}", out.refused);
    let mut labels = BTreeMap::from([("platform_bits".to_owned(), out.label.clone())]);
    let dir = root.join(out.label.trim_start_matches("//"));
    let rust = fs::read_to_string(dir.join("rust/lib.rs"))?;
    let fixed = fs::read_to_string(dir.join("src/lib.rt"))?;
    assert_eq!(rust.matches("pub fn printf(").count(), 1);
    assert_eq!(rust.matches("pub use self::printf as printf_rattle_va_").count(), 2);
    assert_eq!(fixed.matches("#[link_name = \"printf\"]").count(), 2);
    let imports = &out.report["bindings"]["declarations"];
    for (alias, ty) in [("printf_rattle_va_1", "i32"), ("printf_rattle_va_2", "u32")] {
        assert_eq!(imports[alias]["variadic"]["promoted"], json!([ty]));
        assert_eq!(imports[alias]["variadic"]["link_name"], "printf");
    }
    let bindings = BTreeMap::from([("platform_bits".into(), out)]);
    let mut checked = BTreeMap::new();
    for (name, changed) in [("multiple", 1), ("different_tests", 2), ("one", 1), ("zero", 0), ("renamed", 1)] {
        let input = fs::read_to_string(g[name].src.join("lib.rs"))?;
        let (label, changes) = crate::emit::generate_checked(
            root,
            name,
            &g[name],
            &labels,
            &r,
            crate::emit::Inputs { contracts: None, bindings: &bindings },
            &mut vec![],
        )?;
        let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
        let edits = changes.iter().filter(|e| e["rule"] == "variadic C imports").collect::<Vec<_>>();
        if changed == 0 {
            assert!(edits.is_empty())
        } else {
            assert_eq!(edits.len(), 1);
            assert_eq!(edits[0]["sites"].as_array().unwrap().len(), changed);
        }
        let expected = input
            .replace("platform_bits::printf(c\"%d", "platform_bits::printf_rattle_va_1(c\"%d")
            .replace("platform_bits::printf(c\"%u", "platform_bits::printf_rattle_va_2(c\"%u");
        if name == "renamed" {
            let statement = "use platform_bits::printf as log;";
            assert_eq!(edits[0]["removed_imports"][0]["before"], statement);
            assert_eq!(
                text,
                expected
                    .replace(statement, &" ".repeat(statement.len()))
                    .replace("log(", "::platform_bits::printf_rattle_va_1(")
            );
        } else {
            assert_eq!(text, expected);
        }
        labels.insert(name.into(), label);
        checked.insert(name.into(), changes);
    }
    let out = &bindings["platform_bits"];
    out.verify(root, &g, &labels, &checked, &r, "platform_bits")?;
    assert!(out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits").is_err());

    let model = out.specializations.as_ref().unwrap();
    let aliases = &model.clients["one"].aliases;
    let source = root.join("fixture");
    crate::emit::copy(&g["one"].src, &source)?;
    let inspect = crate::resolve::CallCheck {
        resolver: &r,
        name: "one",
        package: &g["one"],
        provider: "platform_bits",
        source: &source,
    };
    let before = inspect.sites(&model.metadata.rust, false)?;
    let approved = root.join(labels["one"].trim_start_matches("//"));
    let body = fs::read_to_string(approved.join("src/lib.rs"))?;
    let altered = body.replace("4u32", "5u32");
    assert_ne!(body, altered);
    fs::write(source.join("lib.rs"), &altered)?;
    let check = |lib: &Path| inspect.check(&before, &model.metadata.rust, lib, aliases);
    let err = check(model.metadata.fixed.as_ref().unwrap()).unwrap_err();
    assert!(format!("{err:#}").contains("changed the variadic Rust call"), "{err:#}");
    fs::write(source.join("lib.rs"), &body)?;
    check(model.metadata.fixed.as_ref().unwrap())?;
    let wrong = root.join("wrong.rs");
    let lib = root.join("libplatform_bits.rmeta");
    let (_, imports) = fixed.split_once('\n').unwrap();
    let other = imports.replace("#[link_name = \"printf\"]", "#[link_name = \"other\"]");
    assert_ne!(imports, other);
    fs::write(&wrong, other)?;
    r.binding_metadata("platform_bits", &wrong, &lib)?;
    let err = check(&lib).unwrap_err();
    assert!(format!("{err:#}").contains("specialized argument types or C symbols changed"), "{err:#}");

    // Rehash the source, receipt and package. Their mutual consistency
    // still cannot substitute for the compiler's original decision.
    let substitute = tempfile::tempdir_in(root)?;
    fs::create_dir(substitute.path().join("src"))?;
    fs::write(substitute.path().join("src/lib.rs"), altered)?;
    fs::copy(approved.join("BUILD.bazel"), substitute.path().join("BUILD.bazel"))?;
    let mut record: Value = serde_json::from_slice(&fs::read(approved.join(CALLS))?)?;
    record["output_sha256"] = json!(crate::emit::hash(&substitute.path().join("src"))?);
    crate::save_json(&substitute.path().join(CALLS), &record)?;
    let new = crate::emit::publish(root, "one", substitute)?;
    assert_ne!(labels["one"], new);
    labels.insert("one".into(), new);
    let err = out.verify(root, &g, &labels, &checked, &r, "platform_bits").unwrap_err();
    assert!(format!("{err:#}").contains("differs from checked package"), "{err:#}");
    Ok(())
}

#[test]
fn skip_suppliers_with_link_side_effects_or_rust_bodies() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    for extra in [
        "static DATA:i32=1;",
        "#[unsafe(no_mangle)] pub fn hidden(){}",
        "#[link(name=\"other\")] unsafe extern \"C\" {fn extra();}",
        r#"core::arch::global_asm!(".section .text");"#,
    ] {
        let p = package(root, "api", &format!("{SYSTEM}\n{extra}"), true)?;
        let error = r.binding_source("platform_bits", &p).unwrap_err();
        assert!(format!("{error:#}").contains("cannot isolate"), "{error:#}");
    }
    let p = package(root, "api", "pub fn getpid()->i32{42}", true)?;
    assert!(r.binding_source("platform_bits", &p)?.is_none());
    Ok(())
}

#[test]
fn uninitialized_fields_keep_identity_bounds_and_privacy() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut types = format!("{SYSTEM}\n");
    types.push_str(
        r#"
mod storage {
    use core::mem::MaybeUninit;
    #[repr(transparent)] #[derive(Copy,Clone)]
    pub(crate) struct Slot<T:Copy>(MaybeUninit<T>);
    #[repr(transparent)] #[derive(Copy,Clone)]
    pub(crate) struct Other<T:Copy>(MaybeUninit<T>);
    #[repr(C)] #[derive(Copy,Clone)]
    pub(crate) struct Record<T:Copy>(MaybeUninit<T>);
    #[repr(transparent)] #[derive(Copy,Clone)]
    pub(crate) struct Initialized<T:Copy>(T);
    #[repr(transparent)] #[derive(Copy,Clone)]
    pub(crate) struct Bounded<T:Copy+Default>(MaybeUninit<T>);
    #[repr(transparent)] #[derive(Copy,Clone)]
    pub(crate) struct Visible<T:Copy>(pub MaybeUninit<T>);
    #[repr(transparent)] #[derive(Copy)]
    pub(crate) struct Manual<T:Copy>(MaybeUninit<T>);
    impl<T:Copy> Clone for Manual<T> {fn clone(&self)->Self{ panic!() }}
    #[repr(transparent)] #[derive(Copy,Clone)]
    pub(crate) struct WithDefault<T:Copy=i32>(MaybeUninit<T>);
}
const BYTES:usize=8;
"#,
    );
    let cases = [
        ("Good", "slot:storage::Slot<[u16;BYTES/2]>,alt:storage::Other<i32>"),
        ("WrongRepr", "slot:storage::Record<i32>"),
        ("WrongInner", "slot:storage::Initialized<i32>"),
        ("ExtraBound", "slot:storage::Bounded<i32>"),
        ("PublicField", "pub slot:storage::Slot<i32>"),
        ("PublicInner", "slot:storage::Visible<i32>"),
        ("OtherClone", "slot:storage::Manual<i32>"),
        ("Pointer", "slot:storage::Slot<*mut i32>"),
        ("DefaultType", "slot:storage::WithDefault<i32>"),
    ];
    let mut graph = Graph::new();
    for (record, fields) in cases {
        types.push_str(&format!("#[repr(C)] #[derive(Copy,Clone)] pub struct {record} {{pub tag:u32,{fields}}}\n"));
        let name = record.to_ascii_lowercase();
        let body = format!(
            "pub unsafe fn read(p:*const platform_bits::{record})->u32 {{unsafe{{platform_bits::getpid();(*p).tag}}}}"
        );
        graph.insert(name.clone(), package(root, &name, &body, false)?);
    }
    graph.insert("platform_bits".into(), package(root, "api", &types, true)?);
    let resolver = Resolver::new(&graph)?;
    let out = project(root, &graph, &crate::graph::order(&graph), &resolver, "platform_bits")?
        .context("no usable private storage")?;
    assert_eq!(out.allowed, BTreeSet::from(["good".into()]), "{:?}", out.refused);
    assert_eq!(out.refused.len(), cases.len() - 1);
    let declarations = &out.report["bindings"]["declarations"];
    assert_eq!(declarations["Good"]["layout"]["maybe_uninit_fields"], json!(["slot", "alt"]));
    assert_eq!(declarations["Good"]["layout"]["fields"][1]["type"], "crate::storage::Slot<[u16; 4]>");
    let source = fs::read_to_string(root.join(out.label.trim_start_matches("//")).join("src/lib.rs"))?;
    for kind in ["Slot", "Other"] {
        assert_eq!(declarations[kind]["private_wrapper"], true);
        assert!(
            source
                .contains(&format!("pub(crate) struct {kind}<T: ::core::marker::Copy>(::core::mem::MaybeUninit<T>);"))
        );
        assert!(!source.contains(&format!("pub use crate::storage::{kind}")));
    }
    Ok(())
}

#[test]
fn checked_records_require_plain_c_layout_and_builtin_clone() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let types = r#"
mod inner {
    pub(crate) mod data {
        #[repr(C)] #[derive(Copy,Clone)]
        pub struct Frame { pub tag:u8,pub count:u32,pub end:u64 }
    }
}
pub use inner::data::Frame;
#[repr(C,packed(2))] #[derive(Copy,Clone)]
pub struct PackedTwo { pub tag:u8, pub count:u32 }
#[repr(C,packed)] #[derive(Copy,Clone)]
pub struct PackedPointer {pub count:u32, pub slot:*mut u16 }
#[repr(C,packed)] #[derive(Copy,Clone)]
pub struct Packed {pub tag:u8,pub count:u32}
#[repr(C)] #[derive(Copy,Clone)]
pub struct NestedPacked {pub count:u32, pub slot:Packed }
#[repr(C,align(16))] #[derive(Copy,Clone)]
pub struct Aligned { pub count:u32 }
#[derive(Copy,Clone)]
pub struct Native { pub count:u32 }
#[repr(C)] #[derive(Copy)]
pub struct Special { pub count:u32 }
impl Clone for Special {fn clone(&self)->Self{ Self{count:self.count+1} }}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Hidden {pub count:u32, reserved:u32}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Nested {pub count:u32,inner:Frame}
#[repr(C)] #[derive(Copy,Clone)]
pub struct View {pub count:u32,pub data:*mut *const Frame,pub sibling:*const Frame}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Recursive {pub count:u32,pub next:*const Recursive}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Left {pub count:u32,pub right:*mut Right}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Right {pub count:u32,pub left:*const Left}
#[repr(C)] #[derive(Copy,Clone)]
pub struct InvalidTarget {pub count:u32,pub item:*const Native}
#[repr(C)] #[derive(Copy,Clone)]
pub struct PackedTarget {pub count:u32,pub item:*const Packed}
mod sibling {
    #[repr(C)] #[derive(Copy, Clone)]
    pub struct Restricted {pub count:u32,pub(crate) other:u32}
}
pub use sibling::Restricted;
#[repr(C)] #[derive(Copy,Clone)]
pub struct Nonrecord {pub count:u32,pub tag:Native}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Chain {pub count:u32,pub inside:Nested, pub again:Nested}
#[repr(C)] #[non_exhaustive] #[derive(Copy,Clone)]
pub struct Open {pub count:u32}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Empty {pub count:u32, pub tail:[u8;0]}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Flags {pub count:u32, pub flags:[bool;2]}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Indirect {pub count:u32, pub ptr:*mut *const i8, pub end:*const *mut *mut core::ffi::c_void}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Fat {pub count:u32, pub ptr:*mut *const [i8]}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Callback {pub count:u32, pub ptr:*mut *const extern "C" fn(i32)}
#[repr(C)] #[derive(Copy,Clone)]
pub struct Row {pub count:u32, pub tag:u8, pub data:[u16;3], pub ptr:*mut core::ffi::c_void, pub end:*const u16}
"#;
    let api = package(root, "api", &format!("{SYSTEM}\n{types}"), true)?;
    let mut g = Graph::from([("platform_bits".to_owned(), api)]);
    for item in [
        "Frame",
        "PackedTwo",
        "PackedPointer",
        "NestedPacked",
        "Aligned",
        "Native",
        "Special",
        "Hidden",
        "Nested",
        "Restricted",
        "Nonrecord",
        "Chain",
        "Open",
        "Empty",
        "Flags",
        "Indirect",
        "View",
        "Recursive",
        "Left",
        "InvalidTarget",
        "PackedTarget",
        "Fat",
        "Callback",
        "Row",
    ] {
        let name = item.to_ascii_lowercase();
        let body = format!(
            r#"
pub unsafe fn f(p:*const u8)->u32 {{
    unsafe {{ platform_bits::getpid(); (*p.cast::<platform_bits::{item}>()).count }}
}}
"#
        );
        g.insert(name.clone(), package(root, &name, &body, false)?);
    }
    let r = Resolver::new(&g)?;
    let out = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing Frame")?;
    assert_eq!(
        out.allowed,
        BTreeSet::from(
            ["frame", "view", "hidden", "nested", "chain", "indirect", "row", "open", "empty"].map(String::from)
        ),
        "{:?}",
        out.refused
    );
    assert_eq!(out.refused.len(), 15);
    let facts = &out.report["bindings"]["declarations"];
    assert_eq!(
        facts["View"]["layout"]["fields"][1],
        json!({"field":"data","type":"*mut *const crate::Frame","offset":8})
    );
    assert_eq!(
        facts["View"]["layout"]["fields"][2],
        json!({"field":"sibling","type":"*const crate::Frame","offset":16})
    );
    for n in ["recursive", "left", "invalidtarget", "packedtarget"] {
        assert!(out.refused.contains_key(n), "{n}");
    }
    assert_eq!(facts["Open"]["layout"]["non_exhaustive"], true);
    assert!(facts["Open"]["item"].as_str().unwrap().contains("#[non_exhaustive]"));
    assert_eq!(facts["Empty"]["layout"]["fields"][1], json!({"field":"tail","type":"[u8; 0]","offset":4}));
    assert_eq!(facts["Hidden"]["layout"]["private_fields"], json!(["reserved"]));
    assert_eq!(facts["Nested"]["layout"]["private_fields"], json!(["inner"]));
    assert_eq!(facts["Chain"]["layout"]["fields"][2], json!({"field":"again","type":"crate::Nested","offset":32}));
    assert_eq!(facts["Chain"]["layout"]["size"], 56);
    assert!(facts["Nested"]["item"].as_str().unwrap().contains("\n    inner: crate::Frame,"));
    assert!(out.refused.contains_key("restricted") && out.refused.contains_key("nonrecord"));
    assert_eq!(
        out.report["bindings"]["declarations"]["Indirect"]["layout"],
        json!({"size":24,"alignment":8,"fields":[
            {"field":"count","type":"u32","offset":0},
            {"field":"ptr","type":"*mut *const i8","offset":8},
            {"field":"end","type":"*const *mut *mut ::core::ffi::c_void","offset":16}
        ]})
    );
    assert_eq!(
        out.report["bindings"]["declarations"]["Row"]["layout"],
        json!({"size":32,"alignment":8,"fields":[
            {"field":"count","type":"u32","offset":0},
            {"field":"tag","type":"u8","offset":4},
            {"field":"data","type":"[u16; 3]","offset":6},
            {"field":"ptr","type":"*mut ::core::ffi::c_void","offset":16},
            {"field":"end","type":"*const u16","offset":24}
        ]})
    );
    let frame = &out.report["bindings"]["declarations"]["Frame"];
    assert_eq!(
        frame["layout"],
        json!({"size":16,"alignment":8,
        "fields":[{"field":"tag","type":"u8","offset":0},{"field":"count","type":"u32","offset":4},
            {"field":"end","type":"u64","offset":8}]})
    );
    let file = root.join(out.label.trim_start_matches("//")).join("src/lib.rs");
    let source = fs::read_to_string(&file)?;
    assert!(source.contains("pub(crate) mod data") && source.contains("offset_of!(Frame, count) == 4"));
    // Keep valid Rust with the same total size and alignment, but change
    // two fields' order. The emitted constant must stop that build.
    let wrong = root.join("bad.rs");
    let alt = source.replace("tag: u8", "swap: u32").replace("count: u32", "tag: u8").replace("swap:", "count:");
    fs::write(&wrong, alt)?;
    let err = r.binding_metadata("platform_bits", &wrong, &root.join("libbad.rmeta")).unwrap_err();
    assert!(format!("{err:#}").contains("offset_of!"), "{err:#}");
    Ok(())
}

#[test]
fn pointer_sentinels_and_aliases_retain_type_and_provenance() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let more = r#"
pub use core::ffi::{c_int,c_void,c_long,c_ulong};
pub type Length=usize;
pub const MAX:*mut c_void=(!0usize) as *mut c_void;
pub const NULL:*const u8=core::ptr::null();
pub const SOME:*mut c_void=1usize as *mut c_void;
pub const ALLOC:*const u8=&42;
"#;
    let api = package(root, "api", &format!("{SYSTEM}\n{more}"), true)?;
    let mut g = Graph::from([("platform_bits".to_owned(), api)]);
    for (name, sentinel) in [("plain", "MAX"), ("addr", "SOME"), ("allocation", "ALLOC")] {
        let body = format!(
            r#"
use {{platform_bits::{{c_void,c_long as Word}},core::ffi::{{c_ulong as Other}}}};
pub fn long(x:Word)->Other{{x as Other}}
pub fn f(ptr:*mut c_void,n:platform_bits::Length)->platform_bits::c_int {{
    let bad=platform_bits::{sentinel};
    if ptr==bad as *mut c_void || ptr.cast_const().cast::<u8>()==platform_bits::NULL || n==0 {{return -1}}
    unsafe{{platform_bits::getpid()}}
}}
"#
        );
        g.insert(name.into(), package(root, name, &body, false)?);
    }
    let r = Resolver::new(&g)?;
    let out = project(root, &g, &crate::graph::order(&g), &r, "platform_bits")?.context("missing declarations")?;
    assert_eq!(out.allowed, BTreeSet::from(["plain".into()]), "{:?}", out.refused);
    for denied in ["addr", "allocation"] {
        assert!(out.refused[denied].contains("more than C declarations"), "{:?}", out.refused);
    }
    let published = root.join(out.label.trim_start_matches("//"));
    let source = fs::read_to_string(published.join("src/lib.rs"))?;
    let proof = fs::read_to_string(published.join("proofs/Lib.antt"))?;
    let manifest = &out.report["bindings"];
    assert_eq!(manifest["proof_sha256"], digest_bytes(proof.as_bytes()));
    assert_eq!(manifest["declarations"]["MAX"]["address"], u64::MAX);
    assert_eq!(manifest["declarations"]["NULL"]["address"], 0);
    assert!(proof.contains("Rattle.platform_bits.crate.src"));
    assert!(proof.contains("MAX-by_hand") && proof.contains("NULL-by_hand"));
    assert!(!proof.contains('@'));
    for fragment in [
        "pub const MAX: *mut ::core::ffi::c_void = (!0usize) as *mut ::core::ffi::c_void;",
        "pub const NULL: *const u8 = 0usize as *const u8;",
        "pub use ::core::ffi::c_void;",
        "pub use ::core::ffi::c_int;",
        "pub use ::core::ffi::c_long;",
        "pub type Length = usize;",
    ] {
        assert!(source.contains(fragment), "{source}");
    }
    assert!(!source.contains("c_ulong"), "{source}");
    Ok(())
}

#[test]
fn record_and_function_share_a_name_without_hiding_a_collision() -> Result<()> {
    let runtime = Runtime::load()?;
    let request = |rows: &str| -> Result<Request> {
        let mut req = Request::new();
        demand(&mut req, &runtime, "api", &format!("{rows}\ncomplete\tapi"), &Bodies::default())?;
        Ok(req)
    };
    let record = "record\traw\tgetpid\t4\t4\tid:i32:0";
    let function = "function\traw\tgetpid\t\ti32";
    let ty = request(record)?;
    let call = request(function)?;
    let both = request(&format!("{record}\n{function}"))?;
    let together = Catalog::new([&both])?;
    let split = Catalog::new([&call, &ty])?;
    assert_eq!(split.items, together.items);
    assert_eq!(split.uses(&ty), BTreeSet::from(["type::getpid"]));
    assert_eq!(split.uses(&call), BTreeSet::from(["getpid"]));
    assert_eq!(split.uses(&both), BTreeSet::from(["getpid", "type::getpid"]));
    for view in [View::Rust, View::Rattle] {
        let src = render(&split.items, view)?;
        assert_eq!(src.matches("pub use crate::raw::getpid;").count(), 1);
        assert!(src.contains("pub struct getpid {") && src.contains("pub fn getpid()"));
        assert!(!src.contains("type::getpid"));
    }
    let separate = request(&function.replace("raw", "func"))?;
    let src = render(&Catalog::new([&ty, &separate])?.items, View::Rust)?;
    assert!(src.contains("use crate::raw::getpid;") && src.contains("use crate::func::getpid;"));
    for bad in [
        request(&function.replace("i32", "u32"))?,
        request(&record.replace("id:i32", "id:u32"))?,
        request("alias\traw\tgetpid\tu32")?,
    ] {
        assert!(Catalog::new([&ty, &call, &bad]).is_err());
    }
    // A distinct type declaration still conflicts even without a call.
    assert!(Catalog::new([&ty, &request("alias\traw\tgetpid\tu32")?]).is_err());
    Ok(())
}

#[test]
fn binding_inventory_is_closed_and_unambiguous() -> Result<()> {
    let runtime = Runtime::load()?;
    let call = "function\traw\tgetpid\t\ti32";
    let end = "complete\tapi";
    for rows in [
        call.to_owned(),
        format!("{call}\n{end}\n{call}"),
        format!("{call}\ncomplete\tother"),
        format!("function\traw\tgetpid\t*mut [u8]\ti32\n{end}"),
        format!("function\t..::raw\tgetpid\t\ti32\n{end}"),
        format!("function\traw\tgetpid\t\ti32\nfunction\traw\tgetpid\t\tu64\n{end}"),
        format!("record\traw\tPair\t16\t8\ta:u8:0,b:u64:4\n{end}"),
        format!("record\traw\tPair\t8\t4\ta:u8:0,a:u32:4\n{end}"),
        format!("record\traw\tPair\t16\t4\ta:u8:0,b:u32:4\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:u8:0,b:u32:4\n{end}"),
        format!("record\traw\tPair\t8\t4\ta:u8:0,b:bool:4\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:*const bool:0\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:*mut other::ffi::c_void:0\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:*mut ::core::ffi::c_void:8\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:[u64; 0]:0\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:[u64; 01]:0\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:[u64; 18446744073709551615]:0\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:[u8; 18446744073709551615]:0\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:[u64; 2]:0\n{end}"),
        format!("record\traw\tPair\t8\t2\ta:[u16; 3]:0,b:u8:4\n{end}"),
        format!("record\traw\tPair\t8\t8\ta:[*const i8; 1]:0\n{end}"),
        format!("sentinel\traw\tFAILED\tusize\t0\n{end}"),
        format!("sentinel\traw\tPTR\t*mut i32\t42\n{end}"),
        format!("alias\traw\tusize\ti32\n{end}"),
        format!("alias\ti32\tAlias\ti32\n{end}"),
    ] {
        assert!(demand(&mut Request::new(), &runtime, "api", &rows, &Bodies::default()).is_err());
    }
    Ok(())
}
