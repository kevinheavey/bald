use bald_llvm_lto_core::{Lib, Module};
use std::path::PathBuf;
use std::process::Command;

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let path = std::env::temp_dir().join(format!("bald-lto-metadata-{}-{nonce}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn plugin_metadata_does_not_require_embedded_codegen_support() {
    let config = std::env::var_os("LLVM_CONFIG").unwrap_or_else(|| "llvm-config".into());
    let query = |flag| {
        let output = Command::new(&config).arg(flag).output().ok()?;
        output.status.success().then(|| PathBuf::from(String::from_utf8_lossy(&output.stdout).trim()))
    };
    let Some((libdir, bindir)) = query("--libdir").zip(query("--bindir")) else {
        eprintln!("skipping: matching LLVM SDK unavailable for plugin metadata regression");
        return;
    };
    let Some(library) =
        ["libLTO.so", "libLTO.dylib", "LTO.dll"].into_iter().map(|name| libdir.join(name)).find(|path| path.is_file())
    else {
        eprintln!("skipping: matching libLTO unavailable for plugin metadata regression");
        return;
    };
    let scratch = Scratch::new();
    let source = scratch.0.join("metadata.c");
    let bitcode = scratch.0.join("metadata.bc");
    std::fs::write(&source, "int metadata_probe_symbol(void) { return 42; }\n").unwrap();
    let output = Command::new(bindir.join(format!("clang{}", std::env::consts::EXE_SUFFIX)))
        .args(["-flto", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&bitcode)
        .output()
        .expect("matching SDK clang can run");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));

    // An isolated package test leaves embedding disabled; workspace feature
    // unification can enable it. Ordinary backend access keeps that policy.
    let enabled = bald_lto_built::require_lto().is_ok();
    match Lib::open(&library) {
        Ok(_) => assert!(enabled),
        Err(error) => {
            assert!(!enabled, "{error}");
            assert!(error.to_string().contains("built without LTO support"), "{error}");
        }
    }
    let runtime = Lib::open_for_metadata(&library).unwrap();
    let bytes = std::fs::read(bitcode).unwrap();
    let module = Module::parse_metadata(&runtime, &bytes).unwrap();
    let metadata = module.metadata();
    assert!(
        metadata
            .symbols
            .iter()
            .any(|(name, _)| { name == b"metadata_probe_symbol" || name == b"_metadata_probe_symbol" })
    );
    assert!(!metadata.triple.is_empty());
    // Releasing libLTO and loading it again must not register its LLVM
    // options twice with a libLLVM that outlived it.
    drop(module);
    drop(runtime);
    let reopened = Lib::open_for_metadata(&library).unwrap();
    assert!(Module::parse_metadata(&reopened, &bytes).is_ok());
}

#[cfg(all(target_os = "linux", not(target_feature = "crt-static")))]
#[test]
fn runtime_strings_preserve_bytes_and_report_missing_or_null_results() {
    use bald_dynamic_library::exports::RuntimeString;
    use bald_dynamic_library::library::DynamicLibrary;

    let scratch = Scratch::new();
    let source = scratch.0.join("versions.c");
    let path = scratch.0.join("versions.so");
    std::fs::write(
        &source,
        r#"
        const char *lto_get_version(void) { return "LLVM version 20"; }
        const char *bald_lto_version(void) { return 0; }
        const char *bald_wasm_metadata_producer(void) { return "\xff"; }
        "#,
    )
    .unwrap();
    let build = Command::new("cc").args(["-shared", "-fPIC"]).arg(source).arg("-o").arg(&path).output().unwrap();
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    let library = DynamicLibrary::open(&path).unwrap();
    assert_eq!(RuntimeString::LtoVersion.read(&library).unwrap(), c"LLVM version 20");
    assert_eq!(RuntimeString::WasmProducer.read(&library).unwrap().to_bytes(), b"\xff");
    assert_eq!(RuntimeString::HelperVersion.read(&library).unwrap_err().to_string(), "null LLVM helper version");
    assert_eq!(
        RuntimeString::WasmVersion.read(&library).unwrap_err().to_string(),
        "libLTO has no bald_wasm_metadata_version"
    );
}
