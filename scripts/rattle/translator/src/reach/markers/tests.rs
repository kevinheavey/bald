use super::super::*;

const COLLECTIONS: &str = r#"allocator-api2="=0.2.21"
hashbrown="=0.15.5""#;
const SLICE_CLIENT: &str = include_str!("../../../fixtures/reach/slice_owner.rs");

#[test]
#[ignore = "requires locked crates, rustc-dev and the staged Rattle toolchain"]
fn storage_application_graph() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let app = root.join("consumer");
    let lib = app.join("tables");
    fs::create_dir_all(lib.join("src"))?;
    fs::write(
        lib.join("Cargo.toml"),
        format!("[package]\nname='tables'\nversion='1.0.0'\nedition='2024'\n[dependencies]\n{COLLECTIONS}\n"),
    )?;
    fs::write(lib.join("src/lib.rs"), SLICE_CLIENT)?;
    consumer(root, "tables={path='tables'}", "fn main(){tables::run();}")?;
    let wrapper = root.join("driver");
    build_wrapper(&wrapper)?;
    let flags = ["--release".into(), "--bin".into(), "consumer".into()];
    let graph = graph::load(&app, &["consumer".into()], false, &flags)?;
    let targets = ["tables".into()];
    let selected = selection(&graph, "consumer", &targets)?;
    let before = root.join("original");
    let after = root.join("reduced");
    let capture = |dir: &Path| trace_for(&app, &wrapper, dir, "consumer", &flags, &selected.watch);
    capture(&before)?;
    let reports = root.join("reports");
    let outcome = evaluate(&app, "consumer", &targets, &flags, (&before, &after), &reports, capture);
    let report: Value = serde_json::from_slice(&fs::read(reports.join("report.json"))?)?;
    ensure!(
        report["validated"] == true && report["storage_refusals"].is_null(),
        "unvalidated storage changes {:?}",
        report["storage_refusals"]
    );
    for name in ["allocator_api2", "tables"] {
        ensure!(report["libraries"][name]["layout_validated"] == true, "missing owner evidence {name}");
    }
    let probes: Value = serde_json::from_slice(&fs::read(reports.join("probes.json"))?)?;
    if let Err(e) = outcome {
        eprintln!("storage labels {}", report["labels"]);
        for (name, status) in probes.as_object().context("missing probe results")? {
            if status["stage"] != "passed MIR" {
                eprintln!("storage {name} {status}");
            }
        }
        return Err(e);
    }
    for name in &selected.selected {
        ensure!(probes[name]["stage"] == "passed MIR", "{name} failed MIR {}", probes[name]);
    }
    let check = Command::new("python3")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["-B", "audit/slice_owner.py"])
        .arg(root)
        .status()?;
    ensure!(check.success(), "allocator or table behavior changed");
    Ok(())
}

#[test]
#[ignore = "requires locked allocator and hash table sources and rustc-dev"]
fn storage_application_keeps_slice_ownership() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let repo = consumer(root, COLLECTIONS, &format!("{SLICE_CLIENT}\nfn main(){{run()}}"))?;
    let flags = ["--release".to_string()];
    let graph = crate::graph::load(&repo, &["consumer".into()], false, &flags)?;
    let name = crate::graph::root_key(&graph, "allocator-api2@0.2.21")?;
    let p = &graph[&name];
    let unit = ident(&name);
    let wrapper = root.join("compiler");
    build_wrapper(&wrapper)?;
    let capture = |name: &str, cuts: &[Cut]| -> Result<PathBuf> {
        let dir = root.join(name);
        overlay(&dir, cuts)?;
        markers::storage::request(&root.join("before"), &dir, cuts)?;
        trace_for(&repo, &wrapper, &dir, "consumer", &flags, std::slice::from_ref(&unit))?;
        Ok(dir)
    };
    let old = capture("before", &[])?;
    let traces = read(&old, std::slice::from_ref(&unit))?;
    let ev = &traces[&unit];
    let cuts = markers::storage::plan(&old, &unit, &p.src, ev)?;
    ensure!(!cuts.is_empty(), "expected dormant collection methods");
    let all = cuts.iter().flat_map(|c| &c.owners).collect::<Vec<_>>();
    for f in ["try_new_uninit_slice_in", "from_raw_in", "leak", "drop", "deref", "deref_mut"] {
        ensure!(
            !cuts
                .iter()
                .filter(|c| c.path.ends_with("boxed.rs"))
                .flat_map(|c| &c.owners)
                .any(|o| o.ends_with(&format!("::{f}"))),
            "unexpected removal of {f}"
        );
    }
    ensure!(all.iter().any(|o| o.ends_with("::try_new_zeroed_slice_in")));
    let r = crate::resolve::Resolver::new(&graph)?;
    let (subset, _) = local_check(&graph, &r, &name, &cuts, &root.join("local"))?;
    let after = capture("after", &cuts)?;
    let matched = compare(&old, &after, &cuts)?;
    ensure!(matched["mono_records"].as_u64().unwrap() > 0 && matched["renumbered_bodies"].as_u64().unwrap() >= 6);
    eprintln!("storage {} sites, {} omitted bodies, {matched}", cuts.len(), all.len());
    let source = fs::read_to_string(subset.src.join("stable/boxed.rs"))?;
    for text in [
        "pub fn try_new_uninit_slice_in",
        "pub fn leak",
        "pub const unsafe fn from_raw_in",
        "Drop for Box",
        "DerefMut for Box",
    ] {
        ensure!(source.contains(text), "missing {text}");
    }
    let changed = after.join(format!("{unit}.markers"));
    let rows = fs::read_to_string(&changed)?;
    let record = rows
        .lines()
        .find(|line| line.starts_with("impl\t") && line.contains("DerefMut"))
        .context("missing DerefMut record")?;
    for column in [6, 7] {
        let original = record.split('\t').nth(column).context("missing impl column")?;
        ensure!(original.contains("DerefMut"));
        fs::write(&changed, rows.replacen(original, &original.replace("DerefMut", "Changed"), 1))?;
        ensure!(compare(&old, &after, &cuts).is_err(), "retained trait column {column} was unchecked");
    }
    fs::write(changed, rows)?;
    let mut projected = graph.clone();
    projected.insert(name.clone(), subset);
    // A separate type alias can make the layout observable without
    // introducing any call. Obtain real compiler records for each case.
    let main = repo.join("src/main.rs");
    let original = fs::read_to_string(&main)?;
    for (folder, ty, why) in
        [("escaped", "[u32]", "outside a checked slice call"), ("sized", "u32", "non-slice type argument")]
    {
        let extra = format!("use allocator_api2::boxed::Box as Buf;\npub type Other = Buf<{ty}, System>;");
        fs::write(&main, format!("{original}\n{extra}\n"))?;
        let proof = capture(folder, &cuts)?;
        let mut refusal = json!({});
        let edits =
            owned::prepare(&proof, &mut projected.clone(), &root.join(format!("refused-{folder}")), &mut refusal)?;
        ensure!(edits.is_empty() && refusal.to_string().contains(why), "unreviewed owner type {ty}: {refusal}");
    }
    fs::write(main, original)?;
    let mut report = json!({});
    let proposals = owned::prepare(&after, &mut projected, root, &mut report)?;
    ensure!(proposals.len() == 2, "owner projection failed {report}");
    let trial = root.join("typed");
    overlay(&trial, &cuts)?;
    let mut changes = BTreeMap::new();
    for (n, change) in proposals {
        let (key, original) = graph.get_key_value(&n).unwrap();
        change.stage(&trial, &original.src)?;
        changes.insert(ident(key), (key, Layout::Owned(Box::new(change))));
    }
    fs::write(trial.join("bindings-only"), "")?;
    trace_for(&repo, &wrapper, &trial, "consumer", &flags, std::slice::from_ref(&unit))?;
    layout::validate(&after, &trial, &traces, &changes)?;
    let path = trial.join(format!("{unit}.reach"));
    let original = fs::read(&path)?;
    let mut checked = String::new();
    std::io::Read::read_to_string(&mut streams::reader(&path)?, &mut checked)?;
    for (first, second) in [
        ("::ptr::drop_in_place\t[T]\n", "::ptr::drop_in_place\tT\n"),
        ("::ptr::NonNull::<[T]>::len\tT\n", "::ptr::NonNull::<[T]>::len\tu8\n"),
        ("::Allocator::deallocate\tA\n", "::Allocator::deallocate\tGlobal\n"),
        ("::convert::From::from\tstd::ptr::NonNull<[", "::convert::From::from\tstd::ptr::NonNull<*const ["),
    ] {
        let changed = checked.replacen(first, second, 1);
        ensure!(checked != changed, "missing owner operation {first:?}");
        fs::write(&path, changed)?;
        ensure!(layout::validate(&after, &trial, &traces, &changes).is_err(), "accepted change to {first:?}");
    }
    fs::write(path, original)?;
    fs::create_dir_all(root.join("staging"))?;
    let projected_resolver = crate::resolve::Resolver::new(&projected)?;
    let (pkg, edits) =
        crate::emit::generate(&root.join("staging"), &name, &projected[&name], &BTreeMap::new(), &projected_resolver)?;
    eprintln!("generated {pkg} {:?}", edits.iter().map(|c| &c["rule"]).collect::<Vec<_>>());
    ensure!(edits.iter().any(|c| c["rule"] == "non-null slice pointers"), "missing slice storage");
    Ok(())
}

pub(super) fn consumer(root: &Path, dep: &str, source: &str) -> Result<PathBuf> {
    let app = root.join("consumer");
    fs::create_dir_all(app.join("src"))?;
    fs::write(app.join("src/main.rs"), source)?;
    fs::write(
        app.join("Cargo.toml"),
        format!("[package]\nname='consumer'\nversion='0.0.0'\nedition='2024'\n[workspace]\n[dependencies]\n{dep}\n"),
    )?;
    let lock = Command::new("cargo").current_dir(&app).args(["generate-lockfile", "--offline"]).output()?;
    ensure!(lock.status.success(), "{}", String::from_utf8_lossy(&lock.stderr));
    Ok(app)
}

#[test]
fn positive_impls_are_not_bodies() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let src = root.join("support/src");
    fs::create_dir_all(&src)?;
    fs::write(root.join("support/Cargo.toml"), "[package]\nname='support'\nversion='1.0.0'\nedition='2024'\n")?;
    fs::write(
        src.join("lib.rs"),
        r#"
#[cfg(target_arch="x86_64")]
use std::arch::x86_64;
pub unsafe trait Safe {
    fn default_view(p:&u8)->&u8 {
        assert!(core::mem::size_of::<*const Self>()!=0);
        p
    }
}
unsafe impl<T> Safe for *mut [T] {}
unsafe impl Safe for *const str {}
macro_rules! hooks {
    ($t:ty) => {
        unsafe impl Safe for extern "C" fn($t) {}
        unsafe impl Safe for extern "system" fn($t) {}
    };
}
hooks!(u8);
hooks!(u16);
macro_rules! registers {
    ($($t:ty),+) => { $(unsafe impl Safe for $t {})+ };
}
registers!(x86_64::__m128, x86_64::__m128i);
pub struct Kept;
impl Kept { #[inline] pub fn measure(x:&[u8])->usize{x.len()} }
"#,
    )?;
    let app = consumer(
        root,
        "support={path='../support'}",
        r#"
fn needs<T:support::Safe>(){}
fn main(){needs::<extern "C" fn(u8)>();needs::<std::arch::x86_64::__m128i>();assert_eq!(support::Kept::measure(&[1,2,3]),3);}
"#,
    )?;
    let driver = root.join("wrapper");
    build_wrapper(&driver)?;
    let flags = ["--release".into(), "--bin".into(), "consumer".into()];
    let targets = ["support".into()];
    let trace = |dir: &Path| trace_for(&app, &driver, dir, "consumer", &flags, &targets);
    let original = root.join("original");
    trace(&original)?;
    let data = read(&original, &targets)?;
    let mut cuts = plan(&src, &data["support"])?;
    assert_eq!(cuts.iter().filter(|c| c.reason == POINTER_DEFAULT).count(), 1);
    let empty = markers::plan(&original, "support", &src)?;
    let count: usize = empty.iter().map(|c| c.owners.len()).sum();
    assert_eq!(count, 4, "{empty:?}");
    cuts.extend(empty);
    let reduced = root.join("reduced");
    overlay(&reduced, &cuts)?;
    trace(&reduced)?;
    let summary = compare(&original, &reduced, &cuts)?;
    assert_eq!(summary["renumbered_bodies"], 1);
    let headers = reduced.join("support.markers");
    let saved = fs::read_to_string(&headers)?;
    let modified = saved.replace("fn(u8)", "fn(i8)");
    assert_ne!(modified, saved);
    fs::write(&headers, modified)?;
    let mismatch = compare(&original, &reduced, &cuts).unwrap_err();
    assert!(format!("{mismatch:#}").contains("retained header changed"), "{mismatch:#}");
    fs::write(app.join("src/main.rs"), "fn needs<T:support::Safe>(){} fn main(){needs::<*mut [u8]>();}")?;
    trace(&root.join("needed"))?;
    let refused = root.join("refused");
    overlay(&refused, &cuts)?;
    let error = trace(&refused).unwrap_err();
    assert!(format!("{error:#}").contains("Safe"), "{error:#}");
    Ok(())
}

#[test]
#[ignore = "requires the locked release dependency, its Cargo host toolchain and Rattle"]
fn marker_library_used_by_the_linker() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let app = consumer(
        root,
        "bytemuck={version='=1.25.2',features=['derive','avx512_simd','extern_crate_alloc']}",
        r#"
#[repr(C)]
#[derive(Clone,Copy,bytemuck::Pod,bytemuck::Zeroable)]
pub struct Record{a:u32,b:u32}
fn main(){
    use bytemuck::Zeroable;
    let mut x=Record::zeroed();
    bytemuck::bytes_of_mut(&mut x)[0]=42;
    assert_eq!(bytemuck::cast_slice::<_,u32>(&[x]),[42,0]);
    let block = [42u8; 128];
    let lanes: [std::arch::x86_64::__m128i;8] = bytemuck::cast(block);
    let pairs: [std::arch::x86_64::__m512i;2] = bytemuck::cast(lanes);
    assert_eq!(bytemuck::cast::<_,[u8;128]>(pairs),block);
}
"#,
    )?;
    let wrapper = root.join("driver");
    build_wrapper(&wrapper)?;
    let flags = ["--release".into(), "--bin".into(), "consumer".into()];
    let targets = ["bytemuck".into()];
    let before = root.join("original");
    let after = root.join("reduced");
    let reports = root.join("reports");
    let capture = |dir: &Path| trace_for(&app, &wrapper, dir, "consumer", &flags, &targets);
    capture(&before)?;
    let outcome = evaluate(&app, "consumer", &targets, &flags, (&before, &after), &reports, capture);
    let report: Value = serde_json::from_slice(&fs::read(reports.join("report.json"))?)?;
    let library = &report["libraries"]["bytemuck"];
    let cuts = library["candidates"].as_array().context("no candidates")?;
    for c in cuts {
        println!("{}:{} {} x{}", c["source"], c["start"], c["reason"], c["owners"].as_array().unwrap().len());
    }
    if let Some(d) = library.get("diagnostic") {
        println!("declined: {d}");
    }
    outcome?;
    assert_eq!(library["decision"], "application subset");
    assert_eq!(report["validated"], true);
    let tool = &report["expected_units"]["bytemuck"]["build_inputs"]["host_macros"]["bytemuck_derive"];
    assert_eq!(tool["sha256"].as_str().context("missing host artifact digest")?.len(), 64);
    assert!(library["transformations"].as_array().unwrap().iter().any(|t| t["rule"] == "nominal vector types"));
    Ok(())
}

#[test]
#[ignore = "requires the locked derive toolchain and Rattle"]
fn downstream_library_receives_checked_projection() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let app = root.join("consumer");
    let lib = app.join("packet");
    fs::create_dir_all(lib.join("src"))?;
    fs::write(
        lib.join("Cargo.toml"),
        r#"
[package]
name="packet"
version="1.0.0"
edition="2024"
[dependencies]
bytemuck={version="=1.25.2",features=["derive"]}
"#,
    )?;
    fs::write(
        lib.join("src/lib.rs"),
        r#"
#[repr(C)]
#[derive(Clone,Copy,bytemuck::Pod,bytemuck::Zeroable)]
pub struct Record{a:u32,b:u32}
pub fn get()->u32 {
    use bytemuck::Zeroable;
    let mut x=Record::zeroed();
    bytemuck::bytes_of_mut(&mut x)[0]=42;
    bytemuck::cast_slice::<_,u32>(&[x])[0]
}
"#,
    )?;
    consumer(root, "packet={path='packet'}", "fn main(){assert_eq!(packet::get(),42);}")?;
    let wrapper = root.join("driver");
    build_wrapper(&wrapper)?;
    let flags = ["--release".into(), "--bin".into(), "consumer".into()];
    let graph = graph::load(&app, &["consumer".into()], false, &flags)?;
    let targets = ["packet".into()];
    let selection = selection(&graph, "consumer", &targets)?;
    assert_eq!(selection.watch, ["bytemuck"]);
    let all = super::super::selection(&graph, "consumer", &[])?;
    assert_eq!(all.watch, selection.watch);
    assert!(all.selected.contains("consumer"));
    let before = root.join("original");
    let after = root.join("reduced");
    let capture = |dir: &Path| trace_for(&app, &wrapper, dir, "consumer", &flags, &selection.watch);
    capture(&before)?;
    let reports = root.join("reports");
    let outcome = evaluate(&app, "consumer", &targets, &flags, (&before, &after), &reports, capture);
    let plan: Value = serde_json::from_slice(&fs::read(reports.join("plan.json"))?)?;
    let deps = &plan["packages"];
    assert_eq!(plan["scope"]["reusable_libraries"], false);
    assert_eq!(deps["bytemuck"]["transformations"][0]["rule"], "closed application");
    assert!(
        deps["packet"]["transformations"]
            .as_array()
            .context("missing packet")?
            .iter()
            .any(|x| x["rule"] == "materialized derive")
    );
    outcome?;
    let report: Value = serde_json::from_slice(&fs::read(reports.join("report.json"))?)?;
    assert_eq!(report["labels"]["packet"], deps["packet"]["label"]);
    assert!(reports.join("coverage.json").is_file());
    Ok(())
}
