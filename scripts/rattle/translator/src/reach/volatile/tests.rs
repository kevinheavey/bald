use super::*;

#[test]
#[ignore = "requires the locked Bald worker graph and the Rattle standard library"]
fn translated_worker_dependencies() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let out = temp.path().join("survey");
    // The worker library alone has no concrete AtomicCell loads. Use a
    // real binary that instantiates the inlined name scan. A library
    // capture of its provider alone only emits the store.
    crate::reach::run("bald-wasm", &["bald-par".into()], &["--release".into()], &out)?;
    let load = |name: &str| -> Result<Value> { Ok(serde_json::from_slice(&fs::read(out.join(name))?)?) };
    let report = load("report.json")?;
    let plan = load("plan.json")?;
    let probes = load("probes.json")?;
    ensure!(report["validated"] == true, "unvalidated projection");
    ensure!(
        report["libraries"]["crossbeam_utils"]["layout"]["rule"] == "closed layout dispatch",
        "missing application load evidence"
    );
    let windows = &report["widths"]["rayon"];
    assert_eq!(windows["validated"], true);
    assert_eq!(windows["rule"], "checked const predecessor");
    assert_eq!(windows["checked"], json!(["library", "test"]));
    assert_eq!(windows["selected_widths"], json!([]));
    assert_eq!(windows["additional_test_widths"], json!([]));
    assert_eq!(windows["tracked_references"], 69);
    let names = ["crossbeam_utils", "crossbeam_epoch", "crossbeam_deque", "rayon_core", "either", "rayon", "bald-par"];
    assert_eq!(probes.as_object().unwrap().len(), names.len());
    for name in names {
        let entry = &plan["packages"][name];
        let evidence = &report["libraries"][name];
        ensure!(
            probes[name]["stage"] == "passed MIR",
            "{name}: {:?} {:?} {:?} {:?}",
            evidence["volatile_refusal"],
            entry["blockers"],
            entry["blocked_by"],
            probes[name]
        );
        if matches!(name, "crossbeam_deque" | "rayon_core") {
            ensure!(
                evidence["layout_validated"] == true
                    && evidence["layout"]["qualified_mir"] == json!(["library", "test"]),
                "missing volatile recheck"
            );
        }
        eprintln!("worker dependency {name} {}", entry["label"]);
    }
    let helper = load("volatile-probe.json")?;
    assert_eq!(helper["status"]["stage"], "passed MIR");
    eprintln!("worker transfer helper {}", helper["label"]);
    Ok(())
}

const SOURCE: &str = r#"
use core::{mem::MaybeUninit as Slot,ptr};
pub struct Storage<V>(pub Slot<V>);
impl<V> Storage<V> {
    unsafe fn peek(&self) -> Slot<V> {
        unsafe { ptr::read_volatile(core::ptr::addr_of!(self.0)) }
    }
    unsafe fn deposit(&mut self, value:Slot<V>) {
        unsafe { ptr::write_volatile(core::ptr::addr_of_mut!(self.0),value) }
    }
    pub unsafe fn cycle(&mut self, v:V)->V{
        unsafe { self.deposit(Slot::new(v)); self.peek().assume_init() }
    }
    pub fn ordinary(&self) -> usize { 42 }
}
"#;

const CLIENT: &str = r#"
use transfer::Storage;
pub struct Packet(pub *mut u8, pub unsafe fn(*mut u8));
pub fn roundtrip(value: Packet)->Packet{
    let mut cell=Storage(core::mem::MaybeUninit::uninit());
    unsafe {cell.cycle(value)}
}
pub fn other()->usize{Storage::<u16>(core::mem::MaybeUninit::new(5)).ordinary()}
"#;

fn fixture(root: &Path, source: &str, client: &str) -> Result<Graph> {
    let mut graph = Graph::new();
    for (name, text) in [("transfer", source), ("consumer", client)] {
        let src = root.join(name).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), text)?;
        let mut p = Package { src, edition: "2021".into(), ..Default::default() };
        if name == "consumer" {
            p.deps.insert("transfer".into());
        }
        graph.insert(name.into(), p);
    }
    Ok(graph)
}

fn project(root: &Path, source: &str, client: &str) -> Result<Graph> {
    let mut graph = fixture(root, source, client)?;
    let order = graph::order(&graph);
    let projected = propose(&graph, &order, "transfer", &Evidence::default(), &root.join("projected"))?;
    for (n, (p, _)) in projected {
        graph.insert(n, p);
    }
    Ok(graph)
}

#[test]
fn bounds_follow_calls_and_only_admit_observed_pairs() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let graph = project(root, SOURCE, CLIENT)?;
    let input = &graph["transfer"];
    let original = fs::read_to_string(root.join("transfer/src/lib.rs"))?;
    assert_eq!(original, SOURCE);
    let projected = fs::read_to_string(input.src.join("lib.rs"))?;
    assert_eq!(projected.matches("where V: crate::__RtPointerSlot").count(), 3);
    assert!(projected.contains("pub fn ordinary(&self) -> usize { 42 }"));
    let r = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    for n in graph::order(&graph) {
        let (label, edits) = crate::emit::generate(root, &n, &graph[&n], &labels, &r)?;
        let dir = root.join(label.trim_start_matches("//"));
        let staged = fs::read_to_string(dir.join("src/lib.rs"))?;
        if n == "transfer" {
            let libraries = crate::support::libraries(root, &dir)?;
            assert_eq!(libraries.len(), 1);
            assert_eq!(libraries[0].name, "rt_volatile");
            assert!(staged.contains("::rt_volatile::read_volatile"));
            assert!(staged.contains("::rt_volatile::write_volatile"));
            let entry = edits.iter().find(|edit| edit["rule"] == "volatile pointer pair transfers").unwrap();
            assert_eq!(entry["sites"].as_array().unwrap().len(), 2);
            assert_eq!(entry["classification"], "foreign");
        } else {
            assert!(staged.contains("unsafe impl ::transfer::__RtPointerSlot for Packet {}"));
            assert!(staged.contains("offset_of!(Packet, 1)"));
        }
        labels.insert(n, label);
    }
    let lib = root.join("libtransfer.rlib");
    ensure!(
        Command::new("rustc")
            .args(["--crate-type=lib", "--edition=2021", "--crate-name=transfer"])
            .arg(input.src.join("lib.rs"))
            .arg("-o")
            .arg(&lib)
            .status()?
            .success(),
        "marker library failed"
    );
    let invalid = CLIENT.replace("pub *mut u8, pub unsafe fn(*mut u8)", "pub u64,pub u64");
    let source = root.join("wrong.rs");
    fs::write(&source, invalid)?;
    let bad = Command::new("rustc")
        .args(["--crate-type=lib", "--edition=2021", "--extern"])
        .arg(format!("transfer={}", lib.display()))
        .arg(&source)
        .arg("-o")
        .arg(root.join("wrong.rlib"))
        .output()?;
    assert!(!bad.status.success() && String::from_utf8(bad.stderr)?.contains(MARKER));
    Ok(())
}

#[test]
fn unsupported_payloads_and_changed_inputs_fail_closed() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    for (i, fields) in [
        "pub [u64;2]",
        "pub u64,pub u64",
        "pub *mut u8,pub usize",
        "pub *mut [u8],pub *const ()",
        "pub *const (),pub *const (),pub ()",
        "pub &'static u8, pub fn()",
    ]
    .into_iter()
    .enumerate()
    {
        let bad = CLIENT.replace("pub *mut u8, pub unsafe fn(*mut u8)", fields);
        let err = project(&root.join(i.to_string()), SOURCE, &bad).unwrap_err();
        assert!(format!("{err:#}").contains("unadmitted concrete payload"), "{err:#}");
    }
    let dropper = format!("{CLIENT}\nimpl Drop for Packet{{fn drop(&mut self){{}}}}\n");
    let err = project(&root.join("drop"), SOURCE, &dropper).unwrap_err();
    assert!(format!("{err:#}").contains("unadmitted concrete payload"), "{err:#}");
    let changed = format!(
        "{CLIENT}\n#[cfg(test)] fn second(x:Packet){{let mut s=Storage(core::mem::MaybeUninit::uninit());unsafe{{s.cycle(x);}}}}\n"
    );
    let err = project(&root.join("test"), SOURCE, &changed).unwrap_err();
    assert!(format!("{err:#}").contains("test-only volatile payload"), "{err:#}");
    let extra = format!("{SOURCE}\n#[cfg(test)] unsafe fn extra(p:*const u8)->u8{{unsafe{{ptr::read_volatile(p)}}}}\n");
    let err = project(&root.join("extra"), &extra, CLIENT).unwrap_err();
    assert!(format!("{err:#}").contains("unsupported volatile observation"), "{err:#}");
    Ok(())
}

#[test]
#[ignore = "requires the locked Bald release dependency graph"]
fn locked_scheduler() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let wrapper = root.join("capture");
    build_wrapper(&wrapper)?;
    let before = root.join("original");
    let app = "bald-par";
    let flags = ["--release".into(), "--lib".into()];
    let capture = |dir: &Path| trace(repo, &wrapper, dir, app, &flags);
    capture(&before)?;
    let mut graph = graph::load(repo, &[app.into()], false, &flags)?;
    crate::script::import(&mut graph, fs::File::open(before.join("cargo.jsonl"))?)?;
    let order = graph::order(&graph);
    let data = read(&before, &order)?;
    ensure!(candidate(&data["crossbeam_deque"]), "missing direct volatile references");
    let mut report = json!({});
    let mut group = prepare(&mut graph, &order, &data, root, &mut report)?;
    ensure!(group.len() == 2, "expected two volatile edits: {report}");
    let family = &group["crossbeam_deque"].report;
    let payload = &group["rayon_core"].report;
    assert_eq!(family["methods"].as_object().unwrap().len(), 13);
    assert_eq!(family["volatile_sites"], 2);
    assert_eq!(payload["calls"].as_object().unwrap().values().map(|v| v.as_u64().unwrap()).sum::<u64>(), 5);
    assert_eq!(payload["rust_fields"], json!(["pointer:8:data", "execute_fn:0:function"]));

    let after = root.join("after");
    let mut changes = BTreeMap::new();
    for n in &order {
        let Some(change) = group.remove(n) else { continue };
        let p = &graph[n];
        for path in std::iter::once(change.report["source"].as_str().unwrap())
            .chain(change.report["additional_source"].as_str())
        {
            let original = p.cargo_source.as_ref().unwrap().join(path).canonicalize()?;
            let dest = after.join("overlay").join(original.strip_prefix("/")?);
            fs::create_dir_all(dest.parent().unwrap())?;
            fs::copy(p.src.join(path), dest)?;
        }
        changes.insert(ident(n), (n, Layout::Volatile(change)));
    }
    fs::write(after.join("bindings-only"), "")?;
    capture(&after)?;
    layout::validate(&before, &after, &data, &changes)?;
    Ok(())
}
