use super::*;
use std::process::Command;

const LIB: &str = r#"
pub fn mix(bias:u8, a:&[u16], delta:i8, b:&mut [u32], c:&mut [i32], enable:bool, d:&mut [u64], n:u64)->u64 {
    if enable {
        for i in 0..a.len() {
            b[i]=u32::from(a[i])+u32::from(bias);
            c[i]=i32::from(a[i])+i32::from(delta);
            d[i]=n.wrapping_add(u64::from(a[i]));
        }
    }
    n ^ (a.len() as u64) ^ ((b.len() as u64) << 8) ^ ((c.len() as u64) << 16) ^ ((d.len() as u64) << 24)
}
pub fn clear(x:&mut [u64]) { x.fill(0) }
"#;

const CLIENT: &str = r#"
fn main(){
    let mut b=[0u32;5];
    let mut c=[0i32;6];
    let mut d=[0u64;7];
    let a=[0u16,600,65535,1];
    let n=u64::MAX-23;
    // SAFETY: the paired producer accepts these disjoint live slices.
    unsafe {
        assert_eq!(specimen::mix(40,&a,-13,&mut b,&mut c,true,&mut d,n),n^0x07060504);
        assert_eq!(b,[40,640,65575,41,0]);
        assert_eq!(c,[-13,587,65522,-12,0,0]);
        assert_eq!(d,[n,576,65511,n+1,0,0,0]);
        assert_eq!(specimen::mix(0,&[],0,&mut [],&mut [],false,&mut [],n),n);
        specimen::clear(&mut d[1..4]);
        assert_eq!(d,[n,0,0,0,0,0,0]);
    }
}
"#;

fn fixture(root: &Path, store: &Path, source: &str, names: &[&str]) -> Result<Artifact> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    let pkg = Package { src, edition: "2024".into(), profile: json!({"debug_assertions":false}), ..Default::default() };
    let graph = Graph::from([("specimen".into(), pkg)]);
    let (label, _) = emit::generate(store, "specimen", &graph["specimen"], &BTreeMap::new(), &Resolver::new(&graph)?)?;
    let mut names = names.iter().map(|s| format!("specimen::{s}")).collect();
    let inputs = capture(&graph, &BTreeSet::from(["specimen".into()]))?;
    build(store, &graph, &BTreeMap::from([("specimen".into(), label)]), &select(&mut names)?, inputs)
}

fn compile(root: &Path, args: &[&str]) -> Result<()> {
    let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output()?;
    let proc = Command::new(Path::new(std::str::from_utf8(&sysroot.stdout)?.trim()).join("bin/rustc"))
        .current_dir(root)
        .arg("--edition=2024")
        .args(args)
        .output()?;
    ensure!(proc.status.success(), "{}", String::from_utf8_lossy(&proc.stderr));
    Ok(())
}

fn execute(root: &Path, dir: &Path, lib: &Path) -> Result<()> {
    fs::copy(lib, root.join("libpaired.so"))?;
    fs::write(root.join("main.rs"), format!("{}{}", fs::read_to_string(dir.join("caller.rs"))?, CLIENT))?;
    compile(root, &["-O", "main.rs", "-L", "native=.", "-l", "dylib=paired", "-o", "client"])?;
    let run = Command::new(root.join("client")).env("LD_LIBRARY_PATH", root).output()?;
    ensure!(run.status.success(), "status {}: {}", run.status, String::from_utf8_lossy(&run.stderr));
    Ok(())
}

#[test]
fn generated_abi_round_trips_mutable_and_empty_slices_across_stack_arguments() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let artifact = fixture(root, root, LIB, &["mix", "clear"])?;
    let dir = root.join(artifact.label.trim_start_matches("//"));
    let functions = &artifact.report["entry_points"];
    assert_eq!(functions.as_object().unwrap().len(), 2);
    assert!(functions["specimen::mix"]["wire"].as_str().unwrap().contains("p4: *mut i32, n4: usize"));
    compile(root, &["--crate-type=rlib", "--crate-name=specimen", "src/lib.rs", "-O"])?;
    compile(
        root,
        &[
            "--crate-type=cdylib",
            dir.join("control.rs").to_str().unwrap(),
            "--extern",
            "specimen=libspecimen.rlib",
            "-O",
            "-o",
            "control.so",
        ],
    )?;
    execute(root, &dir, &root.join("control.so"))?;
    let file = root.join(artifact.overlay.trim_start_matches("//")).join("specimen.rs");
    let client = CLIENT.replace("unsafe {", "{");
    // A module is not the crate root that the generated owner expects.
    // Compile it as its original library and consume its unchanged safe API.
    compile(root, &["--crate-type=rlib", "--crate-name=specimen", file.to_str().unwrap(), "-O", "-Dwarnings"])?;
    fs::write(root.join("native.rs"), client)?;
    compile(
        root,
        &[
            "-O",
            "native.rs",
            "--extern",
            "specimen=libspecimen.rlib",
            "-L",
            "native=.",
            "-l",
            "dylib=paired",
            "-o",
            "native",
        ],
    )?;
    let output = Command::new(root.join("native")).env("LD_LIBRARY_PATH", root).output()?;
    ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    fs::write(dir.join("caller.rs"), "changed")?;
    assert!(artifact.record(root, root).unwrap_err().to_string().contains("changed export"));
    Ok(())
}

#[test]
fn owner_accounts_only_for_newly_unused_items_and_pins_all_inputs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let source = "use core::cmp::max;\n#[inline]\nfn add(a:u16)->u16{ a.wrapping_add(2) }\npub fn next(a:u16)->u16 {max(2,add(a))}\npub fn keep(a:u8)->u8{a}\n";
    let artifact = fixture(root, root, source, &["next"])?;
    let details = &artifact.report["overlay"]["owners"]["specimen"];
    let file = root.join(artifact.overlay.trim_start_matches("//")).join("specimen.rs");
    let code = fs::read_to_string(&file)?;
    assert!(code.contains("fn keep(a:u8)->u8{a}") && code.contains("fn add(a:u16)"));
    assert_eq!(details["sha256"], reports::digest(&file)?);
    assert_eq!(details["expectations"].as_array().unwrap().len(), 2);
    assert!(code.contains("#[expect(dead_code,") && code.contains("#[expect(unused_imports,"));
    assert_eq!(fs::read_to_string(root.join("src/lib.rs"))?, source);
    fs::write(root.join("src/unexpected.rs"), "")?;
    assert!(artifact.record(root, root).unwrap_err().to_string().contains("source tree"));
    fs::remove_file(root.join("src/unexpected.rs"))?;
    let next = fixture(root, root, source, &["next"])?;
    fs::write(&file, "changed")?;
    assert!(next.record(root, root).unwrap_err().to_string().contains("changed export"));
    let bad = format!("{source} fn unrelated(){{}}");
    let err = fixture(root, root, &bad, &["next"]).err().context("existing warning was accepted")?;
    ensure!(format!("{err:#}").contains("original Rust owner fails warning checks"), "{err:#}");
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn stock_rattle_abi_across_registers_and_stack() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let artifact = fixture(tmp.path(), &root, LIB, &["clear", "mix"])?;
    let relative = artifact.label.trim_start_matches("//");
    let status = Command::new("bazel")
        .current_dir(&root)
        .args(["build", "--jobs=2", &format!("{}:shared", artifact.label)])
        .status()?;
    ensure!(status.success(), "failed to build the unproved Rattle ABI test");
    let path = root.join("bazel-bin").join(relative);
    ensure!(reports::digest(&path.join("shared"))? == reports::digest(&path.join("shared.unproved"))?);
    execute(tmp.path(), &root.join(relative), &path.join("shared"))
}

#[test]
fn reject_hidden_or_unrepresentable_abis() -> Result<()> {
    for source in [
        "pub unsafe fn f(_:u32){}",
        "pub fn f(_: *mut u8){}",
        "pub fn f(_:Vec<u8>){}",
        "pub fn f(_: &'static [u32]){}",
        "pub fn f<T>(_:T){}",
        "pub fn f(_: &[u32])->&[u32]{todo!()}",
        "#[inline(always)]pub fn f(){}",
        "#[cfg(any())]pub fn f(){}",
        "pub fn f(#[cfg(any())] _:bool){}",
        "pub fn f()->Option<usize>{None}",
        "pub fn f(callback:extern \"C\" fn(u8)){}",
    ] {
        let f = syn::parse_str(source)?;
        assert!(signature::generate("other", &f, "//x").is_err(), "{source}");
    }
    for request in [vec![], vec!["crate::f"], vec!["x::f::nested"], vec!["x::r#f"], vec!["x::f", "x::f"]] {
        assert!(select(&mut request.into_iter().map(str::to_owned).collect()).is_err());
    }
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let error =
        fixture(root, root, "type u32 = i16; pub fn f(v:u32)->u32{v}", &["f"]).err().context("alias was accepted")?;
    ensure!(format!("{error:#}").contains("mismatched types"), "unexpected rejection: {error:#}");
    Ok(())
}
