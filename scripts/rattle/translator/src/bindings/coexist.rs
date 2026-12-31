//! A projected C provider can be used directly and through a previously
//! checked packed dependency in the very same consumer.
use super::{tests::package, *};
use std::process::Command;

const API: &str = r#"
mod os {
    #[repr(C,packed)]
    #[derive(Copy,Clone)]
    pub struct Notice { pub kind:u32, pub word:u64 }
    unsafe extern "C" {
        pub fn read(fd:i32, data:*mut Notice, count:usize)->isize;
        pub fn fcntl(fd:i32, command:i32,...)->i32;
    }
}
pub use os::*;
"#;

#[test]
fn specialized_call_with_transitive_packed_declarations() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let api = package(root, "api", API, true)?;
    let bridge = package(
        root,
        "bridge",
        r#"
        pub fn read(v:&mut platform_bits::Notice)->u64{
            let _=unsafe{platform_bits::read(-1,v,12)};
            v.word
        }
        pub fn probe()->i32{unsafe{platform_bits::fcntl(-1,1)}}
    "#,
        false,
    )?;
    let mut caller = package(
        root,
        "caller",
        r#"
        pub fn sample(v:&mut platform_bits::Notice)->i32{
            v.word=73;
            let _=unsafe{platform_bits::read(-1,v,12)};
            let first=bridge::probe();
            let next=unsafe{platform_bits::fcntl(-1,2,5i32)};
            first.wrapping_add(next)
        }
    "#,
        false,
    )?;
    caller.deps.insert("bridge".into());
    let graph = Graph::from([("platform_bits".into(), api), ("bridge".into(), bridge), ("caller".into(), caller)]);
    let r = Resolver::new(&graph)?;
    let projection =
        project(root, &graph, &crate::graph::order(&graph), &r, "platform_bits")?.context("missing bindings")?;
    assert_eq!(projection.allowed, BTreeSet::from(["bridge".into(), "caller".into()]), "{:?}", projection.refused);
    let mut labels = BTreeMap::from([("platform_bits".into(), projection.label.clone())]);
    let bindings = BTreeMap::from([("platform_bits".into(), projection)]);
    let mut edits = BTreeMap::new();
    for name in ["bridge", "caller"] {
        let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
        let (label, changes) =
            crate::emit::generate_checked(root, name, &graph[name], &labels, &r, inputs, &mut vec![])?;
        let dir = root.join(label.trim_start_matches("//"));
        ensure!(dir.join("packed.json").is_file(), "lost packed overlay for {name}");
        if name == "caller" {
            let change = changes.iter().find(|c| c["rule"] == CALL_RULE).context("missing specialized call")?;
            assert_eq!(change["checked"], json!(["library", "test"]));
            let text = fs::read_to_string(dir.join("src/lib.rs"))?;
            ensure!(text.contains("fcntl_rattle_va_") && text.contains("bridge::probe()"), "missing fixed callee");
        }
        labels.insert(name.into(), label);
        edits.insert(name.into(), changes);
    }
    bindings["platform_bits"].verify(root, &graph, &labels, &edits, &r, "platform_bits")?;
    Ok(())
}

// Separating the declaration models does not license a cast from a
// record in one view to a record in the other.
#[test]
fn different_models_do_not_merge_nominal_types() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let api = package(dir, "source", API, true)?;
    let graph = Graph::from([("platform_bits".into(), api)]);
    let r = Resolver::new(&graph)?;
    let original = &graph["platform_bits"].src.join("lib.rs");
    let rust = dir.join("libplatform_bits.rmeta");
    let control = dir.join("fixed.rs");
    let fixed = dir.join("libfixed.rmeta");
    fs::write(&control, API.replace("command:i32,...", "command:i32,value:i32"))?;
    r.binding_view("platform_bits", original, &rust, View::Rust)?;
    r.binding_view("platform_bits", &control, &fixed, View::Rattle)?;
    let bridge = dir.join("libbridge.rmeta");
    let check = |name: &str, body: &str, direct: &Path| -> Result<_> {
        let source = dir.join(format!("{name}.rs"));
        fs::write(&source, body)?;
        let mut c = Command::new("rustc");
        c.args([
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata",
            "--target",
            crate::graph::TARGET,
            "--crate-name",
            name,
            "--extern",
        ])
        .arg(format!("platform_bits={}", direct.display()))
        .arg("-L")
        .arg(format!("dependency={}", dir.display()))
        .arg(source)
        .arg("-o")
        .arg(dir.join(format!("lib{name}.rmeta")));
        if name != "bridge" {
            c.arg("--extern").arg(format!("bridge={}", bridge.display()));
        }
        Ok(c.output()?)
    };
    let status = check("bridge", "pub fn handle(_:platform_bits::Notice){}", &rust)?;
    ensure!(status.status.success(), "{}", String::from_utf8_lossy(&status.stderr));
    let app = "pub fn invoke(v:platform_bits::Notice){bridge::handle(v)}";
    let accepted = check("caller", app, &rust)?;
    ensure!(accepted.status.success(), "{}", String::from_utf8_lossy(&accepted.stderr));
    let mismatch = check("caller", app, &fixed)?;
    let err = String::from_utf8_lossy(&mismatch.stderr);
    ensure!(!mismatch.status.success() && err.contains("E0308") && !err.contains("colliding StableCrateId"), "{err}");
    Ok(())
}
