//! Exercise the private Linux binary-object mapping without pulling in
//! all storage users. This source selection is confined to the audit.
use super::*;

const OWNER: &str = "bald-memory-advice";
const IMAGE: &str = "bald-input-binary-object";
const TEST: &str = "mapped_view";

fn read(p: &Package, file: &str, sha: &str) -> Result<String> {
    let data = fs::read(p.src.join(file))?;
    ensure!(digest_bytes(&data) == sha, "review changes to {file}");
    Ok(String::from_utf8(data)?)
}

fn part(parent: &Path, name: &str, p: &Package, deps: &[&str]) -> Result<Package> {
    let src = parent.join(name);
    fs::create_dir(&src)?;
    ensure!(p.target_env.as_deref() == Some("gnu") && deps.iter().all(|k| p.deps.contains(*k)));
    Ok(Package {
        src,
        // Keep the locked origin but distinguish this selected source
        // from the package as a whole in the generated call record.
        package_id: format!("isolated[{name}]:{}", p.package_id),
        deps: deps.iter().map(|d| (*d).to_owned()).collect(),
        profile: p.profile.clone(),
        features: p.features.clone(),
        target_env: p.target_env.clone(),
        target_features: p.target_features.clone(),
        edition: p.edition.clone(),
        ..Default::default()
    })
}

// The Linux implementation of sysconf, its actual page-size selector, the
// errno accessors it calls and the full Linux error conversion and enum.
fn system(parent: &Path, p: &Package) -> Result<Package> {
    ensure!(p.features.iter().any(|s| s == "feature"));
    let sys = part(parent, "nix", p, &["libc"])?;
    let lib = read(p, "lib.rs", "e6332f0926902c8a654bcafd6a354de6ab42d71cda49e14cc2a0f63707e58d73")?;
    let e = read(p, "errno.rs", "d1c09a526d7de66ebefcecda914798e64d05c69f88ed47ecc076483cc1af7fbc")?;
    let u = read(p, "unistd.rs", "914c0a1e3e0aa65cb4be1a80aa049283e13abbaf27c3ab01ccfa8cae065cba50")?;
    let keep = |source: &str, first: usize, last: usize| {
        source.split_inclusive('\n').skip(first - 1).take(last - first + 1).collect::<String>()
    };
    let errno = format!(
        "use libc::c_int;\npub use self::consts::*;\n{}{}{}{}{}\n}}\n{}",
        keep(&e, 37, 39),
        keep(&e, 61, 70),
        keep(&e, 86, 92),
        keep(&e, 102, 105),
        keep(&e, 124, 126),
        keep(&e, 1091, 1382)
    );
    let unistd = format!(
        "use crate::errno::Errno;\nuse crate::Result;\nuse libc::{{c_int, c_long}};\n{}{}\n}}\n{}",
        keep(&u, 2603, 2606),
        keep(&u, 3032, 3032),
        keep(&u, 3194, 3208)
    );
    fs::write(sys.src.join("errno.rs"), errno)?;
    fs::write(sys.src.join("unistd.rs"), unistd)?;
    fs::write(
        sys.src.join("lib.rs"),
        format!(
            "{}pub mod errno;\npub mod unistd;\n{}use std::result;\n{}",
            keep(&lib, 46, 46),
            keep(&lib, 226, 226),
            keep(&lib, 229, 229)
        ),
    )?;
    Ok(sys)
}

fn memory(parent: &Path, p: &Package) -> Result<Package> {
    let mem = part(parent, OWNER, p, &["libc", "nix"])?;
    let root = read(p, "lib.rs", "afbf19843c36ce4d9235ce92a0d05e57cf9204c6e9569ffaa270a25f57fb9f14")?;
    let pages = read(p, "pages.rs", "721146f4da74254c08392e023f221632e38cecd16ac81e235ad85ef7de9c77a9")?;
    let region = read(p, "reservation.rs", "36b562551685b2d274fae28c17630f0203fa040d41386a23635180238fcb7341")?;
    let mut selected = String::new();
    for part in [
        "pub mod pages;",
        "#[cfg(unix)]\npub mod reservation;",
        "#[cfg(any(unix, test))]\nconst HUGE: usize = 2 << 20;",
    ] {
        ensure!(root.matches(part).count() == 1);
        selected.push_str(part);
        selected.push('\n');
    }
    fs::write(mem.src.join("lib.rs"), selected)?;
    fs::write(mem.src.join("pages.rs"), pages.split_once("\n/// Page ranges").context("missing page size")?.0)?;
    fs::write(mem.src.join("reservation.rs"), region)?;
    Ok(mem)
}

#[test]
#[ignore = "locked Bald graph and stock Rattle toolchain"]
fn stage_file_alias() -> Result<()> {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = here.ancestors().nth(3).context("missing repo")?;
    let release = vec!["--release".to_owned()];
    // Bring the independent release resize library into this build so
    // its four-argument remap coexists with the five-argument alias.
    let roots = vec![IMAGE.to_owned(), "bald-input-page-discard".to_owned()];
    let mut g = crate::graph::load(repo, &roots, false, &release)?;
    let scripts = crate::script::collect(repo, &mut g, &roots, false, &release)?;
    ensure!(scripts["successful"] == true, "release build script capture failed");
    ensure!(g["bald-input-page-discard"].deps.contains("memmap2"));
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let provider = g.remove("libc").context("missing C library")?;
    let sys = system(root, &g["nix"])?;
    let mem = memory(root, &g[OWNER])?;
    let view = part(root, TEST, &g[IMAGE], &[OWNER, "libc"])?;
    let file = read(&g[IMAGE], "mapping.rs", "efb4bcbb349cc3366e7edf9c909863ac6e5540297c959b20a0943d1bf6e51533")?;
    fs::write(view.src.join("mapping.rs"), file)?;
    fs::copy(here.join("audit/alias_view.rs"), view.src.join("lib.rs"))?;
    let graph = Graph::from([
        ("nix".into(), sys),
        (OWNER.into(), mem),
        (TEST.into(), view),
        ("libc".into(), provider),
        ("memmap2".into(), g["memmap2"].clone()),
    ]);
    let output = root.join("reports");
    fs::create_dir(&output)?;
    let result = crate::translate(
        graph.clone(),
        graph.keys().cloned().collect(),
        &output,
        crate::Translation {
            action: "probe".to_owned(),
            roots: vec![TEST.to_owned(), "memmap2".to_owned()],
            flags: release,
            driver: None,
            manual: BTreeMap::new(),
            comparison: Default::default(),
            registry_test: false,
            application: None,
            exports: None,
        },
    );
    let plan: Value = serde_json::from_slice(&fs::read(output.join("plan.json"))?)?;
    let packages = &plan["packages"];
    if let Err(e) = result {
        for name in graph.keys() {
            eprintln!("{name}: {} {}", packages[name]["binding_refusal"], packages[name]["blockers"]);
        }
        bail!("cannot stage file alias {e:#} {}", fs::read_to_string(output.join("probes.json")).unwrap_or_default());
    }
    let coverage: Value = serde_json::from_slice(&fs::read(output.join("coverage.json"))?)?;
    let edits = packages[OWNER]["transformations"].as_array().context("missing edits")?;
    let calls = packages[TEST]["transformations"].as_array().context("missing import changes")?;
    ensure!(
        coverage["native_declarations"] == 1
            && edits.len() == 1
            && edits[0]["rule"] == "cfg_select expression"
            && edits[0]["file"] == "reservation.rs"
            && edits[0]["arm"] == 0
            && packages["nix"]["transformations"] == json!([])
            && calls.len() == 1
            && calls[0]["rule"] == "variadic C imports"
            && calls[0]["sites"].as_array().is_some_and(|s| s.len() == 1)
            && calls[0]["sites"][0]["symbol"] == "mremap"
            && calls[0]["sites"][0]["promoted"] == json!(["*mut ::core::ffi::c_void"]),
        "review mapping and page-size changes"
    );
    let mut evidence = BTreeMap::new();
    for name in graph.keys() {
        let unit = &packages[name];
        let original = if name == TEST { IMAGE } else { name };
        let package = if name == "libc" { &graph[name] } else { &g[original] };
        let stage = if name == "libc" { STAGE } else { "passed MIR" };
        ensure!(unit["features"] == json!(package.features));
        ensure!(coverage["packages"][name]["stage"] == stage, "unexpected release stage {name}");
        evidence.insert(
            ident(name),
            json!({"edition":package.edition,"label":unit["label"],"package_id":package.package_id,
            "features":package.features,"original_sha256":crate::emit::hash(&graph[name].src)?,
            "edits":if name=="libc"{Value::Null}else{unit["transformations"].clone()}}),
        );
    }
    println!("alias evidence {}", json!(evidence));
    Ok(())
}
