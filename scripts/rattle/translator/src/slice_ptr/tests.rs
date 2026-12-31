use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;
const INPUT: &str = include_str!("../../fixtures/slice_pointer.rs");

// Use exactly the staged executable statements for the nominal Rust
// control. Strip only the helper's own one-line clauses and ghost model.
// A new syntax or a missing module must fail the control build.
fn rust_control(root: &Path) -> Result<String> {
    fn body(code: &str) -> String {
        let mut result = String::new();
        for line in code.lines() {
            let trimmed = line.trim();
            if matches!(trimmed, "#![dialect(Rust)]" | "#![dialect(Rattle)]" | "#[total]")
                || ["ghost ", "ensures ", "ensures* ", "requires ", "requires* "]
                    .iter()
                    .any(|prefix| trimmed.starts_with(prefix))
            {
                continue;
            }
            result.push_str(line);
            result.push('\n');
        }
        result
    }
    let src = root.join("src");
    let mut main = body(&fs::read_to_string(src.join("lib.rt"))?);
    let model = "impl<T> ::core::marker::Model for Slice<T> {\n}\n";
    ensure!(main.matches(model).count() == 1, "unexpected model definition");
    main = main.replace(model, "");
    for module in [crate::slice_start::MODULE, "mut_start", "pointers", "access"] {
        let decl = format!("mod {module};");
        ensure!(main.matches(&decl).count() == 1, "missing {module}");
        let contents = body(&fs::read_to_string(src.join(format!("{module}.rt")))?);
        main = main.replace(&decl, &format!("mod {module} {{\n{contents}}}"));
    }
    Ok(format!("#![no_std]\n{main}"))
}

#[test]
fn checked_alias_and_two_word_library_agree() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), INPUT)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(root, "wide", &p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|c| c["rule"] == "non-null slice pointers").context("missing pointer edits")?;
    let sites = report["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 12);
    assert_eq!(report["removed_imports"].as_array().unwrap().len(), 1);
    let package = root.join(label.trim_start_matches("//"));
    // A later rewrite may query rustc's instantiated call graph. Every
    // helper must supply MIR for that query as well as type metadata.
    let concrete = r.before_forward("wide", &p, &package.join("src"), &TestScope::default())?;
    assert_eq!(concrete.len(), 2);
    let text = fs::read_to_string(package.join("src/lib.rs"))?;
    let libs = crate::support::libraries(root, &package)?;
    assert_eq!(libs.len(), 1);
    assert_eq!(report["support"]["library"], libs[0].label);
    let helper = root.join(libs[0].label.trim_start_matches("//"));
    for (file, expected) in report["support"]["files_sha256"].as_object().unwrap() {
        assert_eq!(&digest_bytes(&fs::read(helper.join(file))?), expected);
    }
    let nominal = rust_control(&helper)?;
    let exe = root.join("test");
    let code = root.join("control.rs");
    let lib = root.join(format!("lib{NAME}.rlib"));
    let tmp = root.join("helper.rs");
    for (body, library) in [(INPUT, None), (&text, Some(REFERENCE)), (&text, Some(nominal.as_str()))] {
        let mut cmd = Command::new("rustc");
        if let Some(source) = library {
            fs::write(&tmp, source)?;
            ensure!(
                Command::new("rustc")
                    .args(["--edition=2024", "-O", "--crate-name", NAME, "--crate-type=lib"])
                    .arg(&tmp)
                    .arg("-o")
                    .arg(&lib)
                    .status()?
                    .success(),
                "failed to build pointer library"
            );
            cmd.arg("--extern").arg(format!("{NAME}={}", lib.display()));
        }
        fs::write(&code, format!("{body}\nfn main(){{execute()}}"))?;
        ensure!(
            cmd.args(["--edition=2024", "-O"]).arg(&code).arg("-o").arg(&exe).status()?.success(),
            "wide pointer client failed"
        );
        ensure!(Command::new(&exe).status()?.success(), "wide pointer behavior changed");
    }
    for bound in ["Send", "Sync"] {
        fs::write(&code, format!("fn check<T:{bound}>(){{}} fn main(){{check::<::{NAME}::Slice<u8>>()}}"))?;
        let out = Command::new("rustc")
            .args(["--edition=2024", "--emit=metadata", "--extern"])
            .arg(format!("{NAME}={}", lib.display()))
            .arg(&code)
            .arg("-o")
            .arg(&exe)
            .output()?;
        assert!(!out.status.success() && String::from_utf8(out.stderr)?.contains("E0277"));
    }
    fs::write(helper.join("proofs/Access.antt"), "-- removed proof")?;
    assert!(crate::support::libraries(root, &package).is_err());
    Ok(())
}

fn arena_program() -> Result<String> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let source = fs::read_to_string(repo.join("crates/bald-arena-core/src/lib.rs"))?;
    let mut text = include_str!("../../fixtures/slice_arena.in").to_owned();
    for (marker, start, end) in [
        ("// SIZE CHECK", "pub const MAX_ARENA_BYTES:", "#[inline(always)]\npub fn arena_array_size"),
        ("// ROUNDING", "#[inline(always)]\nfn rounded_valid_arena_size", "#[repr(C)]"),
        ("// CURSORS", "cur: Cell<*mut u8>,", "/// Destructor chain"),
        ("// ADJUSTMENTS", "/// Shrink the latest allocation", "/// mmap a zeroed block"),
    ] {
        ensure!(
            source.matches(start).count() == 1 && text.matches(marker).count() == 1,
            "ambiguous arena marker {marker}"
        );
        let body = &source[source.find(start).unwrap()..];
        let (selected, _) = body.split_once(end).context("missing arena boundary")?;
        text = text.replace(marker, selected.trim_end());
    }
    Ok(format!("{INPUT}\n{text}"))
}

#[test]
#[ignore = "used by audit/slice_pointer.py with a staged Rattle workspace"]
fn stage_slice_pointer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    let text = arena_program()?;
    fs::write(src.join("lib.rs"), &text)?;
    let p = Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    let g = Graph::from([("wide".to_string(), p)]);
    let (root, toolchain) = crate::staging::workspace()?;
    let resolver = Resolver::new(&g)?;
    let (label, changes) = emit::generate(&root, "wide", &g["wide"], &BTreeMap::new(), &resolver)?;
    let report = changes.iter().find(|c| c["rule"] == "non-null slice pointers").context("missing pointer edits")?;
    let dependency = report["support"]["library"].as_str().context("missing slice helper")?;
    let nominal = rust_control(&root.join(dependency.trim_start_matches("//")))?;
    println!("wide control {}", serde_json::to_string(&nominal)?);
    println!("wide evidence {} {label} {}", digest_bytes(text.as_bytes()), report["sites"].as_array().unwrap().len());
    crate::probe::run(&root, &toolchain, &g, &["wide".into()], &BTreeMap::from([("wide".into(), label)]), dir.path())?;
    Ok(())
}

#[test]
fn no_raw_metadata_escape_or_foreign_layout_assumption() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let src = root.join("src");
    fs::create_dir(&src)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let write = |body: &str| -> Result<String> {
        fs::write(p.src.join("lib.rs"), body)?;
        resolver.discover("sample", &p, &p.src)
    };
    let shadow = r#"
pub struct NonNull<T:?Sized>(*mut T);
impl<T:?Sized> NonNull<T> {
    pub fn as_ptr(&self) -> *mut T { self.0 }
}
pub fn pass(x: NonNull<[u8]>) -> *mut [u8] { x.as_ptr() }
"#;
    assert!(!candidate(&write(shadow)?));
    let head = "use core::ptr::NonNull as P;\ntype View=P<[u8]>;\n";
    for (body, msg) in [
        ("pub fn expose(v:View)->*mut [u8]{v.as_ptr()}", "projection"),
        ("pub fn expose(v:View)->*mut [u8]{P::as_ptr(v)}", "qualified"),
        ("pub fn expose(v:View)->*mut [u8]{let f=P::as_ptr;f(v)}", "indirect wide"),
        ("pub fn make(v:P<u8>)->View {let f=P::slice_from_raw_parts;f(v,1)}", "indirect wide"),
        ("pub fn make(v:*mut [u8])->Option<View>{P::new(v)}", "unhandled wide"),
        ("pub fn length(v:View)->usize{let f=View::len;f(v)}", "indirect wide"),
        ("pub fn convert(v:View)->*mut str {v.as_ptr() as *mut str}", "projection"),
        ("pub fn convert(v:View)->(usize,usize){unsafe{core::mem::transmute(v)}}", "bit representation"),
        ("pub fn convert(v:View)->(usize,usize){unsafe{core::mem::transmute_copy(&v)}}", "bit representation"),
        ("pub fn from(p:*mut [u8])->View{unsafe{P::new_unchecked(p)}}", "constructor"),
        ("#[repr(C)] pub struct Msg{p:View} pub extern \"C\" fn export(_:Msg){}", "foreign signature"),
        ("#[repr(C)] pub struct Msg{p:View} unsafe extern \"C\" {fn publish(p:Msg);}", "foreign signature"),
        ("unsafe extern \"C\" {static mut VIEW: View;}", "foreign signature"),
        ("#[unsafe(no_mangle)] pub static mut VIEW:Option<View>=None;", "foreign signature"),
        ("#[unsafe(no_mangle)] pub fn send(_:View){}", "foreign signature"),
    ] {
        let facts = write(&format!("{head}{body}"))?;
        let without_declaration =
            facts.lines().filter(|line| !line.starts_with("slice_ptr_edit\t")).collect::<Vec<_>>().join("\n");
        assert!(candidate(&without_declaration), "missed {body} for a consumer");
        let err = plan(&p.src, &facts, false).unwrap_err();
        assert!(err.to_string().contains(msg), "{err} for {body}");
    }
    assert!(!candidate(&write("use std::ptr::NonNull as P; pub fn f(x:P<u32>)->*mut u32{let g=P::as_ptr;g(x)}")?));
    Ok(())
}

#[test]
fn require_direct_bindings_and_check_both_configurations() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let src = root.join("source/src");
    fs::create_dir_all(&src)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let head = "use core::ptr::NonNull as P;\n";
    for (source, message) in [
        ("#[cfg(not(test))] pub fn len(v:P<[u8]>)->usize {v.len()}", "cfg(test)"),
        ("mod rt_slice_ptr {} type Span=P<[u8]>;", "collision"),
        (
            "macro_rules! both {($x:expr)=>{($x,stringify!($x))}} pub fn f(p:P<u8>)->(P<[u8]>, &'static str) {both!(P::slice_from_raw_parts(p,5))}",
            "indirect",
        ),
    ] {
        fs::write(p.src.join("lib.rs"), format!("{head}{source}"))?;
        let err = emit::generate(root, "sample", &p, &BTreeMap::new(), &r).unwrap_err();
        assert!(format!("{err:#}").contains(message), "{err:#} for {source}");
    }
    let source = format!("{head}type X=P<[u8]>;");
    fs::write(p.src.join("lib.rs"), source)?;
    let facts = r.discover("sample", &p, &p.src)?;
    let row = facts.lines().find(|l| l.starts_with("slice_ptr_edit\t")).unwrap();
    assert!(plan(&p.src, &format!("{row}\n{row}"), false).is_err());
    assert!(plan(&p.src, row, true).is_err());
    Ok(())
}
