use std::fs;

use serde_json::json;

use super::super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn parses_loader_names_and_classifies_llvm_imports() {
    let macho = "/SDK with spaces/libLTO.dylib:\n\
        \t@rpath/libLTO.dylib (compatibility version 1.0.0, current version 22.0.0)\n\
        \t/SDK with spaces/libLLVM.dylib (compatibility version 1.0.0, current version 22.0.0)\n\
        \t/usr/lib/libSystem.B.dylib (compatibility version 1.0.0, current version 1345.0.0)\n";
    let pe = "Import {\n  Name: LLVM-C.dll\n  Symbol: LLVMFoo (42)\n}\nImport {\n  Name: KERNEL32.dll\n}\n";
    let result = evaluate(
        r#"import wasm_package as package
macho, pe, names = data
result = [package.macho_dependencies(macho), package.pe_dependencies(pe),
          [package.llvm_dependency(name) for name in names]]"#,
        json!([
            macho,
            pe,
            [
                "LTO.dll",
                "LLVM-C.dll",
                "@rpath/libLLVM.dylib",
                "libLLVM.so.22",
                "KERNEL32.dll",
                "libSystem.B.dylib",
                "libstdc++.so.6"
            ]
        ]),
    );
    assert_eq!(
        result[0],
        json!(["@rpath/libLTO.dylib", "/SDK with spaces/libLLVM.dylib", "/usr/lib/libSystem.B.dylib"])
    );
    assert_eq!(result[1], json!(["LLVM-C.dll", "KERNEL32.dll"]));
    assert_eq!(result[2], json!([true, true, true, true, false, false, false]));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn macho_package_resolves_rpath_and_rejects_a_missing_runtime() {
    let temporary = tempfile::Builder::new().prefix("SDK with spaces ").tempdir().unwrap();
    let root = temporary.path();
    fs::create_dir(root.join("bin")).unwrap();
    fs::create_dir(root.join("lib")).unwrap();
    let binary = root.join("bin/worker");
    let library = root.join("lib/libLLVM.dylib");
    fs::write(&library, b"library").unwrap();
    let responses = json!({
        "-L": format!("{}:\n\t@rpath/libLTO.dylib (compatibility version 1)\n\t@rpath/libLLVM.dylib (compatibility version 1)\n\t/usr/lib/libSystem.B.dylib (compatibility version 1)", binary.display()),
        "-D": format!("{}:\n@rpath/libLTO.dylib", binary.display()),
        "-l": "cmd LC_RPATH\ncmdsize 48\npath @loader_path/../lib (offset 12)",
    });
    let probe = || {
        evaluate(
            r#"from pathlib import Path
from unittest.mock import patch
import wasm_package as package
binary, replies = data
with patch.object(package.sys, "platform", "darwin"), \
     patch.object(package, "run", side_effect=lambda _, flag, path: replies[flag]):
    try:
        result = {name: str(path) for name, path in package.dependencies(Path(binary)).items()}
    except RuntimeError as e:
        result = str(e)"#,
            json!([binary, responses]),
        )
    };
    let deps = probe();
    assert_eq!(deps["@rpath/libLLVM.dylib"], json!(library.canonicalize().unwrap()));
    assert!(!deps.as_object().unwrap().contains_key("@rpath/libLTO.dylib"));
    assert_eq!(deps["/usr/lib/libSystem.B.dylib"], "/usr/lib/libSystem.B.dylib");
    fs::remove_file(library).unwrap();
    assert!(probe().as_str().unwrap().contains("Cannot resolve @rpath/libLLVM"));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn windows_package_resolves_sdk_and_system_dlls_without_path() {
    let temporary = tempfile::Builder::new().prefix("SDK with spaces ").tempdir().unwrap();
    let root = temporary.path();
    let sdk = root.join("SDK");
    let windows = root.join("Windows");
    let system = windows.join("System32");
    fs::create_dir(&sdk).unwrap();
    fs::create_dir_all(&system).unwrap();
    let library = sdk.join("LLVM-C.dll");
    let kernel = system.join("KERNEL32.dll");
    fs::write(&library, b"library").unwrap();
    fs::write(&kernel, b"system").unwrap();
    let imports = "Name: LLVM-C.dll\nName: KERNEL32.dll\nName: api-ms-win-core-synch-l1-2-0.dll";
    let probe = || {
        evaluate(
            r#"from pathlib import Path
from unittest.mock import patch
import wasm_package as package
root, sdk, windows, imports = data
with patch.object(package.sys, "platform", "win32"), \
     patch.dict(package.os.environ, {"PATH": "", "SystemRoot": windows}), \
     patch.object(package, "run", return_value=imports):
    try:
        result = {name: str(path) for name, path in package.dependencies(Path(root)/"worker.exe", [Path(sdk)], "readobj").items()}
    except RuntimeError as e:
        result = str(e)"#,
            json!([root, sdk, windows, imports]),
        )
    };
    let deps = probe();
    assert_eq!(deps["LLVM-C.dll"], json!(library.canonicalize().unwrap()));
    assert_eq!(deps["KERNEL32.dll"], json!(kernel.canonicalize().unwrap()));
    assert!(deps.as_object().unwrap().contains_key("api-ms-win-core-synch-l1-2-0.dll"));
    fs::remove_file(library).unwrap();
    assert!(probe().as_str().unwrap().contains("Cannot resolve LLVM-C.dll"));
}
