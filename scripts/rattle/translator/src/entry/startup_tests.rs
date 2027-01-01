use super::*;

const SLOT: &str = r#"
use std::sync::atomic::{AtomicUsize, Ordering};
static STARTS: AtomicUsize = AtomicUsize::new(0);
extern "C" fn record() {
    assert_eq!(STARTS.fetch_add(1, Ordering::SeqCst), 0);
}
#[used]
#[unsafe(link_section = ".init_array")]
static START: extern "C" fn() = record;
pub fn count() -> usize { STARTS.load(Ordering::SeqCst) }
"#;

const START: &str = r#"
mod boot;
#[expect(clippy::disallowed_methods, reason = "process root")]
fn main(){
    assert_eq!(boot::count(),1);
    println!("started {}",boot::count());
}
"#;

fn boot(root: &Path, slot: &str) -> Result<()> {
    fs::create_dir_all(root.join("src"))?;
    fs::write(root.join("src/boot.rs"), slot)?;
    Ok(())
}

#[test]
fn require_a_single_unobserved_constructor_in_both_executables() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path();
    let main = src.join("main.rs");
    let graph = graph::Graph::new();
    let resolver = Resolver::new(&graph)?;
    let p =
        Package { src: src.to_owned(), edition: "2024".into(), binaries: [main.clone()].into(), ..Default::default() };
    fs::write(&main, START)?;
    let inspect = |test| startup::capture(src, &resolver.entry("runner", &p, src, test)?);
    fs::write(src.join("boot.rs"), SLOT)?;
    let good = inspect(false)?.context("missing startup slot")?;
    assert_eq!(Some(good), inspect(true)?);
    for changed in [
        SLOT.replace(".init_array", ".init_array.100"),
        SLOT.replace("#[used]", ""),
        SLOT.replace("fn() = record", "fn() = {record}"),
        SLOT.replace("static START:", "pub static START:"),
        SLOT.replace("extern \"C\"", ""),
        SLOT.replace("STARTS.load", "START(); STARTS.load"),
        format!("{SLOT}\n#[used] #[unsafe(link_section=\".init_array\")] static NEXT:extern \"C\" fn()=record;"),
    ] {
        fs::write(src.join("boot.rs"), &changed)?;
        let error = inspect(false).unwrap_err();
        ensure!(
            error.to_string().contains("constructor") || error.to_string().contains("retained"),
            "unexpected rejection: {error:#}"
        );
    }
    fs::write(src.join("boot.rs"), SLOT.replace("#[used]", "#[cfg(not(test))] #[used]"))?;
    assert!(inspect(false)?.is_some() && inspect(true)?.is_none());
    fs::write(src.join("boot.rs"), SLOT)?;
    fs::write(&main, START.replace("println!", "let _callback = main; println!"))?;
    assert!(inspect(false).unwrap_err().to_string().contains("private, unreferenced"));
    Ok(())
}

#[test]
fn refuse_indirect_startup_state_changes() -> Result<()> {
    let d = tempfile::tempdir()?;
    let src = d.path().join("src");
    fs::create_dir(&src)?;
    let main = src.join("main.rs");
    let p = Package { src: src.clone(), edition: "2024".into(), binaries: [main.clone()].into(), ..Default::default() };
    let graph = graph::Graph::new();
    let resolver = Resolver::new(&graph)?;
    for (before, why) in [
        ("use std::env::remove_var as clear; fn main(){unsafe{clear(\"var\")}}", "remove_var"),
        ("use std::env::set_var as set; fn main(){unsafe{set(\"var\",\"value\")}}", "set_var"),
        ("unsafe extern \"C\" { #[link_name=\"clearenv\"] fn clear()->i32; } fn main(){unsafe{clear();}}", "clearenv"),
        ("fn main(){let _=std::env::home_dir();}", "home_dir"),
        ("macro_rules! fetch {()=>{std::env::args()}} fn main(){let _=fetch!();}", "expanded"),
    ] {
        fs::write(&main, before)?;
        let raw = resolver.entry("reader", &p, &src, false)?;
        let problem = crate::process_inputs::apply(d.path(), &src, "reader", &p, &resolver, &raw).unwrap_err();
        ensure!(format!("{problem:#}").contains(why), "expected {why} in {problem:#}");
        assert_eq!(fs::read_to_string(&main)?, before);
    }
    fs::write(&main, "mod env{pub fn args(){}} fn main(){env::args()}")?;
    let raw = resolver.entry("reader", &p, &src, false)?;
    assert!(crate::process_inputs::apply(d.path(), &src, "reader", &p, &resolver, &raw)?.is_none());
    Ok(())
}

const READERS: &str = r#"
use std::env::args_os as stream;
use std::env as os;
use std::os::unix::ffi::OsStrExt;
pub fn input() -> os::ArgsOs { stream() }
pub fn show() {
    let mut args=input();
    println!("len {}",args.len());
    while let Some(first)=args.next(){
        println!("arg {:?}",first.as_bytes());
        if let Some(last)=args.next_back(){
            println!("tail {:?}",last.as_bytes());
        }
    }
    assert_eq!(args.len(),0);
    let mut pairs = os::vars_os();
    while let Some((key,value))=pairs.next(){
        println!("pair {:?} {:?} {:?}",key.as_bytes(),value.as_bytes(),pairs.size_hint());
    }
    for key in ["T","raw","A","A=B","", "NO_MATCH"] {
        match os::var(key){
            Ok(text)=>println!("utf {:?}",text.as_bytes()),
            Err(os::VarError::NotUnicode(value))=>println!("bytes {:?}",value.as_bytes()),
            Err(os::VarError::NotPresent)=>println!("absent"),
        }
    }
    if os::var_os("TEXT").is_some() {
        for arg in os::args().rev(){println!("argtext {:?}",arg.as_bytes());}
        for (k,v) in os::vars(){println!("kvtext {:?} {:?}",k.as_bytes(),v.as_bytes());}
    }
    println!("temp {:?}",os::temp_dir().as_os_str().as_bytes());
}
#[cfg(test)]
pub fn test_only() -> usize { std::env::args_os().count() }
"#;

fn observe(image: &Path, case: u8) -> Result<Vec<u8>> {
    use std::{
        ffi::OsStr,
        os::unix::{ffi::OsStrExt, process::CommandExt},
    };
    let mut cmd = Command::new(image);
    cmd.arg0("runner").env_clear();
    match case {
        0 => {}
        1 => {
            cmd.args(["one", "", "three"]).env("TEXT", "").env("A", "B=c").env("TMPDIR", "");
        }
        2 => {
            cmd.arg(OsStr::from_bytes(b"arg\xff"))
                .env("raw", OsStr::from_bytes(b"\xfe"))
                .env("T", "")
                .env("TMPDIR", OsStr::from_bytes(b"/tmp/\x80"));
        }
        3 => {
            cmd.env(OsStr::from_bytes(b"key\xff"), "a=b").env("A", "");
        }
        _ => unreachable!(),
    }
    let out = cmd.output()?;
    ensure!(out.status.success() && out.stderr.is_empty(), "unexpected hosted output, case {case}: {out:?}");
    Ok(out.stdout)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn link_and_run_startup_before_main() -> Result<()> {
    let d = tempfile::tempdir()?;
    let repo = d.path();
    let slot = SLOT.replace("fn record() {", "fn record() { storage::show();");
    boot(repo, &slot)?;
    let app = START.replace(
        "fn main(){",
        "fn main(){ assert_eq!(storage::input().len(), std::env::args_os().len()); storage::show();",
    );
    let graph = tree(repo, &app)?;
    fs::write(repo.join("storage/src/lib.rs"), READERS)?;
    let result = Command::new("cargo")
        .args(["build", "--offline", "--locked", "--quiet", "--release", "--target", graph::TARGET])
        .env("CARGO_TARGET_DIR", repo.join("build"))
        .current_dir(repo)
        .output()?;
    ensure!(
        result.status.success() && result.stdout.is_empty() && result.stderr.is_empty(),
        "original failed: {result:?}"
    );
    let output = tempfile::tempdir()?;
    let policy = crate::Translation {
        action: "probe".into(),
        roots: vec!["runner".into()],
        flags: vec!["--release".into()],
        manual: Default::default(),
        driver: None,
        comparison: Default::default(),
        registry_test: false,
        application: None,
        exports: None,
    };
    crate::translate(graph.clone(), graph.keys().cloned().collect(), output.path(), policy)?;
    let plan: Value = serde_json::from_slice(&fs::read(output.path().join("plan.json"))?)?;
    let label = plan["packages"]["runner"]["label"].as_str().context("no startup executable")?;
    let (root, _) = crate::staging::workspace()?;
    let dir = support::checked_package(&root, label, "runner")?;
    let evidence: Value = serde_json::from_slice(&fs::read(dir.join(startup::MANIFEST))?)?;
    assert_eq!(evidence["slot"], "START");
    assert_eq!(evidence["callback"], "boot::record");
    assert_eq!(evidence["custom_allocator"], false);
    assert_eq!(evidence["output_sha256"], emit::hash(&dir.join("src"))?);
    let target = format!("{label}:runner");
    let status = Command::new("bazel").current_dir(&root).args(["build", "--jobs=1", &target]).status()?;
    let exe = root.join("bazel-bin").join(label.trim_start_matches("//")).join("runner");
    ensure!(
        status.success() && exe.with_extension("unproved").is_file() && !exe.with_extension("verdict").exists(),
        "unexpected startup image"
    );
    let reference = repo.join("build").join(graph::TARGET).join("release/runner");
    let supplier = plan["packages"]["storage"]["label"].as_str().context("no dependency label")?;
    let provider = support::checked_package(&root, supplier, "storage")?;
    let inputs =
        |dir: &Path| support::dependency(&root, dir, crate::process_inputs::MANIFEST, crate::process_inputs::NAME);
    assert!(inputs(&provider)?.is_some());
    assert_eq!(inputs(&provider)?, inputs(&dir)?);
    for case in 0..=3 {
        let expected = observe(&reference, case)?;
        assert!(expected.ends_with(b"started 1\n"));
        assert_eq!(expected, observe(&exe, case)?, "case {case}");
    }
    ensure!(fs::read_to_string(repo.join("src/boot.rs"))? == slot);
    Ok(())
}
