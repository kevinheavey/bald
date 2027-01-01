use super::*;
use std::process::Command;

#[path = "startup_tests.rs"]
mod startup_tests;

const LIB: &str = r#"
use std::alloc::{GlobalAlloc,Layout,System};
use std::sync::atomic::{AtomicUsize,Ordering};
pub struct Pool(AtomicUsize);
impl Pool{
    pub const fn new()->Self {Self(AtomicUsize::new(0))}
    pub fn events(&self)->usize {self.0.load(Ordering::SeqCst)}
    fn event(&self,l:Layout,n:usize){
        if l.align()==256{self.0.fetch_or(n,Ordering::SeqCst);}
    }
}

unsafe impl GlobalAlloc for Pool{
    unsafe fn alloc(&self,l:Layout)->*mut u8 {
        self.event(l,1);
        unsafe{System.alloc(l)}
    }
    unsafe fn alloc_zeroed(&self,l:Layout)->*mut u8 {
        self.event(l,2);
        unsafe{System.alloc_zeroed(l)}
    }
    unsafe fn dealloc(&self,p:*mut u8,l:Layout){
        self.event(l,4);
        unsafe{System.dealloc(p,l)}
    }
    unsafe fn realloc(&self,p:*mut u8,l:Layout,n:usize)->*mut u8{
        if l.align()==256 && n==4097 {
            self.event(l,16);
            return std::ptr::null_mut()
        }
        self.event(l,8);
        unsafe{System.realloc(p,l,n)}
    }
}
"#;
const APP: &str = r#"
use std::alloc::{Layout,alloc,alloc_zeroed,realloc,dealloc};
#[global_allocator]
static STORE:storage::Pool=storage::Pool::new();

fn main(){
    assert_eq!(env!("CARGO_BIN_NAME"), "runner");
    assert_eq!(env!("CARGO_CRATE_NAME"), "runner");
    let first=Layout::from_size_align(79,256).unwrap();
    let second=Layout::from_size_align(599,256).unwrap();
    unsafe{
        let p=alloc(first);
        assert!(!p.is_null());
        assert_eq!(p as usize%256,0);
        p.write(91);
        p.add(78).write(52);
        let q=realloc(p,first,599);
        assert!(!q.is_null());
        assert_eq!(q as usize%256,0);
        assert_eq!(q.read(),91);
        assert_eq!(q.add(78).read(),52);
        q.add(598).write(33);
        let failed=realloc(q,second,4097);
        assert!(failed.is_null());
        assert_eq!(q.read(),91);
        assert_eq!(q.add(598).read(),33);
        dealloc(q,second);
        // Keep the allocation observable. An optimizer can otherwise
        // replace all the reads with the known zero result.
        let z=std::hint::black_box(alloc_zeroed(first));
        assert!(!z.is_null());
        for i in 0..79{assert_eq!(z.add(i).read(),0);}
        dealloc(z,first);
    }
    println!("{} {}",env!("CARGO_PKG_NAME"),STORE.events());
}
"#;

fn tree(root: &Path, app: &str) -> Result<graph::Graph> {
    fs::create_dir_all(root.join("storage/src"))?;
    fs::create_dir_all(root.join("src"))?;
    fs::write(root.join("storage/src/lib.rs"), LIB)?;
    fs::write(root.join("src/main.rs"), app)?;
    fs::write(root.join("storage/Cargo.toml"), "[package]\nname='storage'\nversion='1.0.0'\nedition='2024'\n")?;
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname='runner'\nversion='1.0.0'\nedition='2024'\n[dependencies]\nstorage={path='storage'}\n[workspace]\n",
    )?;
    let status = Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?;
    ensure!(status.success(), "cannot generate fixture lock");
    let (g, _) = graph::resolve(root, &["runner".into()], false, &["--release".into()])?;
    Ok(g)
}

fn generate_for(root: &Path, app: &str) -> Result<(String, Vec<Value>)> {
    let g = tree(root, app)?;
    let r = Resolver::new(&g)?;
    let (storage, _) = emit::generate(root, "storage", &g["storage"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("storage".into(), storage)]);
    generate(root, "runner", &g, &labels, &r, &BTreeMap::new())?.context("missing fixture dependency")
}

#[test]
fn missing_suppliers_propagate_without_hiding_target_errors() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let g = tree(root, APP)?;
    let r = Resolver::new(&g)?;
    assert!(generate(root, "runner", &g, &BTreeMap::new(), &r, &BTreeMap::new())?.is_none());
    let mut changed = g.clone();
    changed.get_mut("runner").unwrap().cargo_env.insert("CARGO_BIN_NAME".into(), "another".into());
    assert!(generate(root, "runner", &changed, &BTreeMap::new(), &Resolver::new(&changed)?, &BTreeMap::new()).is_err());
    Ok(())
}

#[test]
fn preserve_the_selected_static_and_reuse_the_existing_allocator_bridge() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let (label, changes) = generate_for(root, APP)?;
    let package = support::checked_package(root, &label, "runner")?;
    assert_eq!(changes.len(), 1);
    assert_eq!(changes[0]["owner"], "STORE");
    assert_eq!(changes[0]["type"], "::Pool");
    assert_eq!(changes[0]["methods"].as_object().unwrap().len(), 4);
    let main = fs::read_to_string(package.join("src/main.rs"))?;
    assert!(main.contains("GlobalAlloc::alloc_zeroed(&super::STORE, layout)"));
    assert!(main.contains("GlobalAlloc::realloc(&super::STORE, p, layout, new_size)"));
    assert_eq!(main.matches("#[global_allocator]").count(), 1);
    assert!(main.starts_with(&APP.replace("#[global_allocator]", &" ".repeat("#[global_allocator]".len()))));
    assert_eq!(fs::read_to_string(root.join("src/main.rs"))?, APP);
    assert_eq!(support::libraries(root, &package)?[0].label, changes[0]["library"]);
    assert_eq!(emit::forms::package(root, &label)?["root"], "binary_rs");
    Ok(())
}

#[test]
fn apply_target_configuration_to_both_executables_before_selecting_the_allocator() -> Result<()> {
    let d = tempfile::tempdir()?;
    let source = format!(
        r#"
        #[cfg(not(target_env="gnu"))]
        compile_error!("inactive environment");
        #[cfg(test)]
        #[test]
        fn check_target(){{
            let active=cfg!(target_env="gnu");
            assert!(active);
        }}
        {APP}"#
    );
    let (label, changes) = generate_for(d.path(), &source)?;
    let package = support::checked_package(d.path(), &label, "runner")?;
    let main = fs::read_to_string(package.join("src/main.rs"))?;
    assert!(!main.contains("target_env"));
    assert!(main.contains("GlobalAlloc::alloc(&super::STORE, layout)"));
    assert!(changes.iter().any(|c| c["checked"] == json!(["binary", "test"])));
    assert_eq!(changes.last().unwrap()["owner"], "STORE");
    // The original assert! text is part of the panic message. The
    // transformation must not quietly change that observable input.
    let direct = source
        .replace("let active=cfg!(target_env=\"gnu\");", "")
        .replace("assert!(active)", "assert!(cfg!(target_env=\"gnu\"))");
    let other = tempfile::tempdir()?;
    let error = generate_for(other.path(), &direct).unwrap_err();
    assert!(format!("{error:#}").contains("cfg rewrite changes the other Rust configuration"));
    Ok(())
}

#[test]
fn refuse_ambiguous_and_expanded_process_allocators() -> Result<()> {
    for (app,why) in [
        (APP.replace("#[global_allocator]","#[cfg_attr(not(test),global_allocator)]"),"allocator differs"),
        (APP.replace("fn main()", "mod rt_system {}\nfn main()"),"allocator helper collision"),
        (APP.replace("#[global_allocator]\nstatic STORE:storage::Pool=storage::Pool::new();",
            "macro_rules! pick { () => { #[global_allocator] static STORE:storage::Pool=storage::Pool::new(); } } pick!();"),
            "unsupported global allocator"),
    ]{
        let d=tempfile::tempdir()?;
        let e=generate_for(d.path(),&app).unwrap_err();
        ensure!(format!("{e:#}").contains(why),"expected {why}: {e:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn probe_and_link_an_executable_with_a_stateful_allocator() -> Result<()> {
    let d = tempfile::tempdir()?;
    let repo = d.path();
    let graph = tree(repo, APP)?;
    let target = repo.join("build");
    let result = Command::new("cargo")
        .args(["run", "--offline", "--locked", "--quiet", "--release", "--target", graph::TARGET])
        .env("CARGO_TARGET_DIR", &target)
        .current_dir(repo)
        .output()?;
    ensure!(
        result.status.success() && result.stdout == b"runner 31\n" && result.stderr.is_empty(),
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
    let read = |file: &str| -> Result<Value> { Ok(serde_json::from_slice(&fs::read(output.path().join(file))?)?) };
    let plan = read("plan.json")?;
    let progress = &read("coverage.json")?["progress"];
    assert_eq!(progress["generated_libraries"], 1);
    assert_eq!(progress["generated_binaries"], 1);
    assert_eq!(progress["passed_mir"], 2);
    let label = plan["packages"]["runner"]["label"].as_str().context("no generated executable")?;
    let (root, _) = crate::staging::workspace()?;
    let link = |package: &str| -> Result<()> {
        let target = format!("{package}:runner");
        let build = Command::new("bazel").current_dir(&root).args(["build", "--jobs=1", &target]).status()?;
        let image = root.join("bazel-bin").join(package.trim_start_matches("//")).join("runner");
        ensure!(
            build.success() && image.with_extension("unproved").is_file() && !image.with_extension("verdict").exists(),
            "wrong executable status"
        );
        let translated = Command::new(&image).output()?;
        ensure!(
            translated.status.success() && translated.stdout == result.stdout && translated.stderr.is_empty(),
            "translated failed: {translated:?}"
        );
        Ok(())
    };
    link(label)?;
    // Rattle's Allocator operates on raw lengths, including zero.
    // A separate client tests that interface. Calling Rust GlobalAlloc
    // directly on a zero-sized layout would violate its preconditions.
    let package = support::checked_package(&root, label, "runner")?;
    let temp = tempfile::Builder::new().prefix("allocator_edge_").tempdir_in(&root)?;
    let fixture = temp.path();
    fs::copy(package.join("BUILD.bazel"), fixture.join("BUILD.bazel"))?;
    fs::create_dir(fixture.join("src"))?;
    let entry = fs::read_to_string(package.join("src/main.rs"))?;
    ensure!(entry.matches("fn main()").count() == 1);
    let driver = include_str!("resize.rs.in");
    fs::write(fixture.join("src/main.rs"), format!("{}\n{driver}", entry.replace("fn main()", "fn standard()")))?;
    link(&format!("//{}", fixture.file_name().unwrap().to_str().unwrap()))?;
    Ok(())
}
