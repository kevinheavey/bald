use super::*;

const API: &str = r#"
pub enum Handle {}
pub type Mode = i32;
pub const FIRST: Mode = 0;
pub const LAST: Mode = 7;
unsafe extern "C" {
    pub fn entry(mode:Mode)->bool;
    pub fn accepts(h:*const Handle)->bool;
}
mod selected {
    use super::*;
    #[used]
    static KEEP: unsafe extern "C" fn(Mode)->bool=entry;
}
pub fn plain()->u32{42}
"#;
const CODE: &str = r#"
#include <unistd.h>
typedef enum Modes {FIRST=0, HIDDEN=3, LAST=7} Mode;
typedef struct Body { int len; } Handle;
__attribute__((visibility("hidden"))) __thread int count;
__attribute__((weak)) int optional(void){return 1;}
__attribute__((constructor)) static void arrive(void){(void)write(1,"start\n",6);}
__attribute__((destructor)) static void leave(void){(void)write(1,"finish\n",7);}
_Bool entry(Mode m){count++;return m==LAST;}
_Bool accepts(const Handle* h){return h!=0;}
"#;
fn hooks(dir: &Path) -> Result<Graph> {
    fs::create_dir(dir.join("src"))?;
    fs::write(
        dir.join("Cargo.toml"),
        format!("[workspace]\n[package]\nname={NAME:?}\nversion=\"0.1.0\"\nedition=\"2024\"\n"),
    )?;
    fs::write(dir.join("src/lib.rs"), API)?;
    fs::write(dir.join("sample.c"), CODE)?;
    fs::write(
        dir.join("build.rs"),
        r#"
use std::process::Command;
fn main(){
    let dir=std::env::var("OUT_DIR").unwrap();
    assert!(Command::new("cc").args(["-c","-fPIC","-gdwarf-4","-O2","-ffunction-sections","sample.c","-o",&format!("{dir}/sample.o")]).status().unwrap().success());
    assert!(Command::new("ar").current_dir(&dir).args(["rcsD","libsample.a","sample.o"]).status().unwrap().success());
    println!("cargo::rustc-link-lib=static=sample");
    println!("cargo::rustc-link-search=native={dir}");
}
"#,
    )?;
    graph(dir)
}

#[test]
fn match_named_types_and_reject_wrong_declarations() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let graph = hooks(temp.path())?;
    let p = &graph[NAME];
    let output = p.script.as_ref().unwrap();
    let data = bytes(&output.dir, "sample")?;
    assert!(Library::inspect("sample", &data).is_err());
    let library = output.archive.as_ref().unwrap();
    let inventory = library.report()["inventory"]["startup"].clone();
    assert_eq!(inventory["arrays"][".init_array"][0]["function"], "arrive");
    assert_eq!(inventory["arrays"][".fini_array"][0]["function"], "leave");
    assert_eq!(inventory["thread_locals"], json!(["count"]));
    assert_eq!(inventory["weak_functions"], json!(["optional"]));
    for name in ["count", "optional", "arrive", "leave"] {
        assert!(!library.exports.contains_key(name));
    }
    let resolver = Resolver::new(&graph)?;
    let inspect = |code: &str| -> Result<Value> {
        fs::write(p.src.join("lib.rs"), code)?;
        let rows = resolver.imports(NAME, p, &p.src, false)?;
        let (bindings, _) = retention::bindings(library, &rows, true)?;
        dwarf::check(&data, library, &bindings)
    };
    let evidence = inspect(API)?;
    let input = &evidence["entry"]["enum_inputs"]["0"];
    assert_eq!(input["typedef"], "Mode");
    assert_eq!(input["variants"], json!([["FIRST", 0], ["HIDDEN", 3], ["LAST", 7]]));
    assert_eq!(input["requires_review"], true);
    for (old, new) in [
        ("LAST: Mode = 7", "LAST: Mode = 5"),
        ("Mode", "Other"),
        ("Handle", "Something"),
        ("*const", "*mut"),
        ("->bool", "->u8"),
        ("entry(mode:Mode)", "entry(mode:i32)"),
        ("accepts", "optional"),
    ] {
        let e = inspect(&API.replace(old, new)).unwrap_err();
        assert!(
            e.to_string().contains("native signature") || e.to_string().contains("missing from the native archive"),
            "{old} -> {new}: {e:#}"
        );
    }
    Ok(())
}

#[test]
fn reject_missing_ambiguous_and_observable_anchors() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let graph = hooks(temp.path())?;
    let p = &graph[NAME];
    let library = p.script.as_ref().unwrap().archive.as_ref().unwrap();
    let r = Resolver::new(&graph)?;
    let check = |code: String| -> Result<()> {
        fs::write(p.src.join("lib.rs"), &code)?;
        let rows = r.imports(NAME, p, &p.src, false)?;
        let tree = syn::parse_file(&code)?;
        let mut edited = code.clone();
        retention::prepare(library, &p.src, &rows, &tree, &mut edited)?;
        assert_eq!((edited.len(), edited.lines().count()), (code.len(), code.lines().count()));
        assert!(!edited.contains("used"));
        retention::bindings(library, &rows, true)?;
        Ok(())
    };
    check(API.into())?;
    check(API.replace("#[used]", "# [\n /* retention */ used ]"))?;
    for (from, to) in [
        ("#[used]", ""),
        ("#[used]", "#[cfg(test)] #[used]"),
        ("#[used]", "#[used] #[allow(dead_code)]"),
        ("static KEEP", "pub static KEEP"),
        ("static KEEP", "static mut KEEP"),
        ("=entry;", "=entry; #[used] static SECOND:unsafe extern \"C\" fn(Mode)->bool=entry;"),
        ("=entry;", "=entry; pub fn address()->usize{ KEEP as usize }"),
        ("=entry;", "={entry};"),
        ("#[used]", "#[used] #[unsafe(link_section = \".special\")]"),
    ] {
        let err = check(API.replace(from, to)).unwrap_err();
        assert!(!err.to_string().contains("error[E"), "malformed control {to}: {err:#}");
    }
    Ok(())
}

#[test]
fn unsupported_arrays_and_extra_objects_remain_blocked() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    for (i, bad) in [
        CODE.replace("constructor)", "constructor(101))"),
        CODE.replace("static void arrive", "void arrive"),
        CODE.replace("constructor", "used,section(\".ctors\")"),
        CODE.to_owned(),
    ]
    .into_iter()
    .enumerate()
    {
        let archive = format!("sample{i}.a");
        fs::write(dir.join("sample.c"), bad)?;
        let mut names = vec!["sample.o"];
        for (src, obj) in [("sample.c", "sample.o"), ("other.c", "other.o")] {
            if src == "other.c" {
                if i != 3 {
                    continue;
                }
                fs::write(dir.join(src), "int extra(void){return 0;}")?;
                names.push(obj);
            }
            ensure!(
                Command::new("cc")
                    .current_dir(dir)
                    .args(["-c", "-O2", "-fPIC", "-ffunction-sections", src, "-o", obj])
                    .status()?
                    .success()
            );
        }
        ensure!(Command::new("ar").current_dir(dir).args(["rcsD", &archive]).args(&names).status()?.success());
        let data = fs::read(dir.join(archive))?;
        assert!(Library::scan("sample", &data, Some(Inventory::default())).is_err(), "case {i}");
    }
    Ok(())
}

pub(super) fn linked_slot(path: &Path, evidence: &Value) -> Result<()> {
    let data = fs::read(path)?;
    let file = ElfFile64::<object::LittleEndian>::parse(&*data)?;
    let label = evidence["retention"]["label"].as_str().unwrap();
    let mut symbols = file.symbols().filter(|s| s.name().ok() == Some(label));
    let slot = symbols.next().context("missing retained native pointer")?;
    ensure!(
        symbols.next().is_none()
            && slot.size() == 8
            && slot.is_local()
            && slot.kind() == SymbolKind::Data
            && slot.address() % 8 == 0,
        "ambiguous or invalid retained pointer"
    );
    let section = file.section_by_index(slot.section_index().unwrap())?;
    let offset = usize::try_from(slot.address() - section.address())?;
    let word = u64::from_le_bytes(section.data()?[offset..offset + 8].try_into()?);
    let mut targets = BTreeSet::new();
    for s in file.symbols() {
        if s.kind() == SymbolKind::Text
            && s.is_definition()
            && s.name().ok() == evidence["retention"]["slot"]["symbol"].as_str()
        {
            targets.insert(s.address());
        }
    }
    let mut addresses = vec![];
    if let Some(relocs) = file.dynamic_relocations() {
        for (at, reloc) in relocs {
            if at == slot.address() {
                ensure!(matches!(
                    reloc.flags(),
                    object::RelocationFlags::Elf { r_type: object::elf::R_X86_64_RELATIVE }
                ));
                addresses.push(u64::try_from(reloc.addend())?);
            }
        }
    }
    match addresses.as_slice() {
        [] => ensure!(targets.contains(&word), "missing retained target at {word:#x}"),
        [v] => ensure!(targets.contains(v), "wrong retained target"),
        _ => bail!("multiple relocations in retained slot"),
    }
    Ok(())
}

#[test]
#[ignore = "requires Rattle, Bazel and the cached standard library"]
fn preserve_startup_and_shutdown_without_a_client_call() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = hooks(tmp.path())?;
    let (root, tools) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let (label, _) = crate::emit::generate(&root, NAME, &graph[NAME], &BTreeMap::new(), &r)?;
    let dir = root.join(label.trim_start_matches("//"));
    let evidence: Value = serde_json::from_slice(&fs::read(dir.join("native.json"))?)?;
    assert_eq!(evidence["retention"]["slot"]["owner"], "selected::KEEP");
    assert_eq!(evidence["retention"]["slot"]["symbol"], "entry");
    assert_eq!(evidence["retention"]["sha256"], crate::reports::digest(&dir.join("retained.s"))?);
    let source = fs::read_to_string(dir.join("src/lib.rs"))?;
    assert!(source.contains("static KEEP") && !source.contains("#[used]"));
    crate::probe::run(
        &root,
        &tools,
        &graph,
        &[NAME.into()],
        &BTreeMap::from([(NAME.into(), label.clone())]),
        tmp.path(),
    )?;
    let main = r#"fn main(){assert_eq!(archive_sample::plain(),42);println!("BODY");}"#;
    let expected = b"start\nBODY\nfinish\n";
    crate::compare::fixture::rust_graph_client(&graph, &r, NAME, main, expected)?;
    crate::compare::fixture::linked_client(&root, &label, main, expected, "cc_deps=[],", |path| {
        linked_slot(path, &evidence)
    })
}

#[test]
fn only_mark_foreign_blocks_selected_by_the_compiler() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let _ = hooks(dir)?;
    // An earlier-edition crate need not spell unsafe on extern blocks.
    let manifest = dir.join("Cargo.toml");
    fs::write(&manifest, fs::read_to_string(&manifest)?.replace("2024", "2021"))?;
    let original = dir.join("src");
    let start = API.find("unsafe extern").unwrap();
    let end = API.find("mod selected").unwrap();
    let body = format!("{}mod imports;\npub use imports::*;\n{}", &API[..start], &API[end..]);
    fs::write(original.join("lib.rs"), body)?;
    let active = API[start..end].replacen("unsafe ", "", 1);
    let inactive = r#"#[cfg(any())] extern "C" {fn absent();}"#;
    fs::write(original.join("imports.rs"), format!("use super::*;\n{active}{inactive}\n"))?;
    let unused = r#"extern "C" { fn unrelated(); }"#;
    fs::write(original.join("unused.rs"), unused)?;
    let g = graph(dir)?;
    let resolver = Resolver::new(&g)?;
    let (label, changes) = crate::emit::generate(dir, NAME, &g[NAME], &BTreeMap::new(), &resolver)?;
    let src = dir.join(label.trim_start_matches("//")).join("src");
    let changed = fs::read_to_string(src.join("imports.rs"))?;
    assert!(changed.contains(&format!("unsafe {active}")) && changed.contains(inactive), "{changed}");
    assert_eq!(fs::read_to_string(src.join("unused.rs"))?, unused);
    assert!(changes.iter().any(|c| c["rule"] == "explicit unsafe C blocks" && c["count"] == 1));
    Ok(())
}

#[test]
fn never_accept_a_tls_relocation_in_a_type() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let g = hooks(temp.path())?;
    let p = &g[NAME];
    let output = p.script.as_ref().unwrap();
    let mut data = bytes(&output.dir, "sample")?;
    let library = output.archive.as_ref().unwrap();
    let rows = Resolver::new(&g)?.imports(NAME, p, &p.src, false)?;
    let (bindings, _) = retention::bindings(library, &rows, true)?;
    let entry = ArchiveFile::parse(&*data)?.members().next().unwrap()?;
    let (start, _) = entry.file_range();
    let file = ElfFile64::<object::LittleEndian>::parse(entry.data(&*data)?)?;
    let section = file.section_by_name(".debug_info").unwrap();
    let (base, _) = section.file_range().unwrap();
    let (offset, _) = section
        .relocations()
        .find(|(_, r)| matches!(r.flags(), object::RelocationFlags::Elf { r_type: object::elf::R_X86_64_DTPOFF32 }))
        .context("control needs GCC's TLS relocation in .debug_info")?;
    // Without the recognized variable address operator the TLS exception
    // must fail, even if all imported function signatures are intact.
    let i = usize::try_from(start + base + offset - 1)?;
    assert_eq!(data[i], gimli::DW_OP_const8u.0);
    data[i] = gimli::DW_OP_const8s.0;
    let err = dwarf::check(&data, library, &bindings).unwrap_err();
    assert!(err.to_string().contains("TLS relocation outside"), "{err:#}");
    Ok(())
}
