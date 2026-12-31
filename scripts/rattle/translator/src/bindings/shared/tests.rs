use super::super::tests::package;
use super::*;

const PROVIDER: &str = "platform_bits";
const API: &str = r#"
mod os {
    #[repr(C)]
    #[derive(Clone,Copy)]
    pub struct Header { pub flag:u32,pub count:u32 }
    #[repr(C,packed)]
    #[derive(Clone,Copy)]
    pub struct Packet { pub flag:u32,pub count:u64 }
    unsafe extern "C" {
        pub fn read(fd:i32,data:*mut Header,count:usize)->isize;
        pub fn write(fd:i32,data:*const Packet,count:usize)->isize;
        pub fn fcntl(fd:i32, cmd:i32,...)->i32;
    }
    pub fn private_impl()->u32{0}
}
pub use os::*;
"#;
const BRIDGE: &str = r#"
pub struct Token;
impl From<Token> for platform_bits::Header {
    fn from(_:Token)->Self{Self{flag:4,count:8}}
}
pub fn offer(h:&mut platform_bits::Header)->i32{
    let _=unsafe{platform_bits::read(-1,h,8)};
    unsafe{platform_bits::fcntl(-1,1)}
}
pub fn send(x:&platform_bits::Packet)->u64{
    let _=unsafe{platform_bits::write(-1,x,12)};
    x.count
}
"#;
const CALLER: &str = r#"
pub fn acquire()->i32{
    let mut h:platform_bits::Header=bridge::Token.into();
    let _=unsafe{platform_bits::read(-1,&mut h,8)};
    let a=bridge::offer(&mut h);
    let b=unsafe{platform_bits::fcntl(-1,2,9i32)};
    a.wrapping_add(b)
}
#[test]fn inventory(){let mut h:platform_bits::Header=bridge::Token.into(); assert_eq!(h.flag,4); h.count+=1;assert_eq!(h.count,9);}
"#;
fn example(dir: &Path) -> Result<(Graph, Value)> {
    let mut g = Graph::from([
        (PROVIDER.to_owned(), package(dir, PROVIDER, API, true)?),
        ("bridge".into(), package(dir, "bridge", BRIDGE, false)?),
        ("caller".into(), package(dir, "caller", CALLER, false)?),
    ]);
    g.get_mut("caller").unwrap().deps.insert("bridge".into());
    let mut units = serde_json::Map::new();
    for (name, p) in &mut g {
        p.package_id = format!("source-{name}");
        units.insert(name.clone(), json!({"package_id":p.package_id}));
    }
    Ok((
        g,
        json!({"scope":"selected application only","validated":true,"application":"program","expected_units":units,"target":crate::graph::TARGET}),
    ))
}
#[test]
fn shared_record_requires_complete_resolution() -> Result<()> {
    let d = tempfile::tempdir()?;
    let (graph, scope) = example(d.path())?;
    let r = Resolver::new(&graph)?;
    let order = crate::graph::order(&graph);
    let check = |scope| project_in(d.path(), &graph, &order, &r, PROVIDER, scope)?.context("missing projection");
    let p = check(None)?;
    ensure!(!p.allowed.contains("caller") && p.refused["caller"].contains("E0277"), "{:?}", p.refused);
    let p = check(Some(&scope))?;
    ensure!(p.allowed.contains("caller"), "{:?}", p.refused);
    let proofs = &p.report["bindings"]["consumers"]["caller"]["checks"];
    let replay = &proofs["shared_records"];
    assert_eq!(replay["declarations"], json!({"bridge":["Header"]}));
    assert_eq!(replay["via"], json!(["bridge"]));
    assert_eq!(replay["sources"]["bridge"], crate::emit::hash(&graph["bridge"].src)?);
    assert_eq!(proofs["mir_sha256"].as_array().unwrap().len(), 2);
    let mut scope = scope.clone();
    scope["expected_units"]["bridge"]["package_id"] = json!("stale");
    let bad = check(Some(&scope))?;
    ensure!(
        !bad.allowed.contains("caller") && bad.refused["caller"].contains("unvalidated shared"),
        "{:?}",
        bad.refused
    );
    Ok(())
}

#[test]
fn undeclared_and_unreviewed_dependencies_stay_blocked() -> Result<()> {
    let d = tempfile::tempdir()?;
    let (graph, scope) = example(d.path())?;
    fs::write(
        graph["bridge"].src.join("lib.rs"),
        format!("{BRIDGE}\npub fn hidden()->u32{{platform_bits::private_impl()}}"),
    )?;
    let r = Resolver::new(&graph)?;
    let order = crate::graph::order(&graph);
    let failure = project_in(d.path(), &graph, &order, &r, PROVIDER, Some(&scope))
        .err()
        .context("published unreviewed dependency")?;
    ensure!(format!("{failure:#}").contains("no fully checked binding consumer"), "{failure:#}");
    Ok(())
}

fn generated(root: &Path, native: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let (mut graph, mut scope) = example(d.path())?;
    // An indirect user of the same declaration provider publishes a
    // target-only trait. Both Rust graphs must see its checked Rust input.
    let text = r#"
pub struct FileName(pub std::path::PathBuf);
impl core::ops::Deref for FileName {
    type Target=std::path::Path;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
pub fn token() -> bridge::Token { bridge::Token }
"#;
    let mut middle = package(d.path(), "middle", text, false)?;
    middle.deps = BTreeSet::from(["bridge".to_owned()]);
    middle.package_id = "source-middle".into();
    scope["expected_units"]["middle"] = json!({"package_id":middle.package_id});
    graph.insert("middle".into(), middle);
    // This dependency supplies an overridden fold that only exists as
    // generated forwarding metadata. Recomputing a TestDesc digest with
    // original Cargo dependencies would quietly lose that graph.
    let mut meter = package(d.path(), "meter", super::super::dispatch_tests::METER, false)?;
    meter.deps.clear();
    meter.package_id = "source-meter".into();
    scope["expected_units"]["meter"] = json!({"package_id":meter.package_id});
    graph.insert("meter".into(), meter);
    graph.get_mut("caller").unwrap().deps.extend(["middle".to_owned(), "meter".to_owned()]);
    let caller = CALLER
        .replace("bridge::Token.into()", "middle::token().into()")
        .replace("let a=bridge::offer", "assert_eq!(sum(meter::Meter),42);\n    let a=bridge::offer");
    fs::write(
        graph["caller"].src.join("lib.rs"),
        format!("{caller}\nfn sum<I:Iterator<Item=u32>>(items:I)->u32{{items.fold(5u32, |a,b|a+b)}}\n"),
    )?;
    let r = Resolver::new(&graph)?;
    let order = crate::graph::order(&graph);
    let projection = project_in(root, &graph, &order, &r, PROVIDER, Some(&scope))?.context("missing C declarations")?;
    ensure!(projection.refused.is_empty(), "{:?}", projection.refused);
    let mut labels = BTreeMap::from([(PROVIDER.to_owned(), projection.label.clone())]);
    let bindings = BTreeMap::from([(PROVIDER.to_owned(), projection)]);
    let mut edits = BTreeMap::new();
    for name in ["bridge", "middle", "meter", "caller"] {
        let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
        let (label, changes) =
            crate::emit::generate_checked(root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
        if name == "caller" {
            let change = changes.iter().find(|e| e["rule"] == CALL_RULE).context("missing calls")?;
            let replay = &change["shared_records"];
            let caller = root.join(label.trim_start_matches("//"));
            assert!(fs::read_to_string(caller.join("src/lib.rs"))?.contains("::meter::__bald_dispatch"));
            assert!(change["dispatch"].is_object());
            ensure!(replay["dependencies"]["bridge"] == labels["bridge"], "wrong bridge label");
            assert_eq!(replay["dependencies"]["middle"], labels["middle"]);
            let middle = root.join(labels["middle"].trim_start_matches("//"));
            assert!(middle.join(crate::dyn_views::CONTROL).is_file());
            assert!(fs::read_to_string(middle.join("src/lib.rs"))?.contains("DerefUnsized"));
            assert_eq!(replay["staged_mir_sha256"].as_array().unwrap().len(), 2);
        }
        labels.insert(name.into(), label);
        edits.insert(name.into(), changes);
    }
    let binding = &bindings[PROVIDER];
    binding.verify(root, &graph, &labels, &edits, &r, PROVIDER)?;
    if native {
        // Exercise a nominal value returned by the upstream Rust impl.
        // No user input, signal handlers or valid descriptors are involved.
        crate::compare::fixture::native_c_client(
            root,
            &labels["caller"],
            "fn main(){let v=caller::acquire();assert_eq!(v,-2);println!(\"{}\",v)}",
            b"-2\n",
        )?;
    }
    let checked = &binding.report["bindings"]["consumers"]["caller"]["checks"]["shared_records"];
    let path = &binding.shared["caller"];
    let original = &edits["caller"].iter().find(|e| e["rule"] == CALL_RULE).unwrap()["shared_records"];
    let verify = |replay: &Value| path.verify(&graph, checked, Some((root, &labels)), Some(replay));
    verify(original)?;
    for field in ["dependencies", "declarations", "staged_mir_sha256"] {
        let mut forged = original.clone();
        forged[field] = Value::Null;
        ensure!(verify(&forged).is_err(), "accepted missing {field}");
    }
    let mut forged = original.clone();
    forged["dependencies"]["other"] = json!(labels["bridge"]);
    ensure!(verify(&forged).is_err(), "accepted an extraneous dependency");
    let old = fs::read(graph["bridge"].src.join("lib.rs"))?;
    fs::write(graph["bridge"].src.join("lib.rs"), format!("{BRIDGE}\n// stale\n"))?;
    let rejected = binding.verify(root, &graph, &labels, &edits, &r, PROVIDER);
    ensure!(rejected.is_err(), "accepted changed bridge source");
    fs::write(graph["bridge"].src.join("lib.rs"), old)?;
    let mut stale = labels.clone();
    stale.insert("bridge".into(), labels["caller"].clone());
    ensure!(binding.verify(root, &graph, &stale, &edits, &r, PROVIDER).is_err(), "accepted changed bridge label");
    binding.verify(root, &graph, &labels, &edits, &r, PROVIDER)
}

#[test]
fn staged_declarations_are_checked_in_both_models() -> Result<()> {
    generated(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn native_shared_record() -> Result<()> {
    generated(&crate::staging::workspace()?.0, true)
}

#[test]
#[ignore = "locked Bald GNU/Linux dependencies, rustc-dev and the installed C runtime"]
fn locked_output_signal_and_lease_calls() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).context("missing repo")?;
    let release = vec!["--release".to_owned()];
    let roots = [
        "bald-process-lifetime",
        "bald-jobserver-unix",
        "bald-exiting",
        "bald-memory-advice",
        "bald-output-patch-write",
        "bald-output-retain-sparse",
        "bald-last-level-cache",
        "bald-timing",
        "bald-output-stage",
        "bald-output-lease",
    ]
    .map(str::to_owned);
    let mut graph = crate::graph::load(repo, &roots, false, &release)?;
    let scripts = crate::script::collect(repo, &mut graph, &roots, false, &release)?;
    ensure!(scripts["successful"] == true, "incomplete build input");
    let selected = ["bald-output-stage", "bald-output-lease", "bald-memory-advice"].map(str::to_owned);
    let units = crate::graph::closure(&graph, &selected)?;
    graph.retain(|k, _| units.contains(k));
    assert_eq!(
        graph["nix"].features,
        ["event", "feature", "fs", "poll", "process", "resource", "sched", "signal", "time", "uio", "user", "zerocopy"]
    );
    assert_eq!(graph["libc"].features, ["default", "extra_traits", "std"]);
    let r = Resolver::new(&graph)?;
    let order = crate::graph::order(&graph);
    ensure!(order.len() == graph.len(), "incomplete dependency order");
    let expected = graph
        .iter()
        .map(|(name, p)| (ident(name), json!({"package_id":p.package_id})))
        .collect::<serde_json::Map<_, _>>();
    let scope = json!({"validated":true,"application":"signal_and_lease_fixture","scope":"selected application only","target":crate::graph::TARGET,"expected_units":expected});
    let d = tempfile::tempdir()?;
    let binding =
        project_in(d.path(), &graph, &order, &r, "libc", Some(&scope))?.context("missing libc declarations")?;
    for n in &selected {
        ensure!(binding.allowed.contains(n), "missing C binding for {n}: {:?}", binding.refused);
    }
    let report = &binding.report["bindings"];
    let client = &report["consumers"]["bald-output-stage"];
    let evidence = &client["checks"]["shared_records"];
    let common = evidence["declarations"]["nix"].as_array().context("missing shared nix records")?;
    assert!(common.contains(&json!("sigaction")));
    for symbol in ["sigaction", "F_WRLCK", "F_UNLCK", "SYS_rt_sigprocmask"] {
        ensure!(
            client["uses"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v == symbol || v.as_str().is_some_and(|s| s.ends_with(symbol))),
            "missing signal or lease declaration {symbol}"
        );
    }
    assert_eq!(client["checks"]["mir_sha256"].as_array().unwrap().len(), 2);
    assert!(binding.specializations.as_ref().unwrap().clients.contains_key("bald-output-stage"));
    Ok(())
}
