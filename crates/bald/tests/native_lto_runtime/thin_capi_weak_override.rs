use bald_llvm_lto::{Session, native::NativeInput};
use bald_llvm_lto_types::CompileOptions;
use bald_test_support_lto::{llvm_config_program, llvm_toolchain};
use std::process::Command;

fn run(command: &mut Command) -> String {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

/// A weak definition in one ThinLTO module overridden by a strong one in
/// another: the C API must keep the strong copy exported, or the weak
/// module's reference is left undefined.
#[test]
fn capi_thin_keeps_a_strong_definition_that_overrides_a_weak_one() {
    if llvm_config_program().is_none() {
        assert!(std::env::var_os("BALD_REQUIRE_NATIVE_LTO").is_none());
        eprintln!("skipping: the libLTO C API ThinLTO test requires an LLVM SDK");
        return;
    }
    let (bin, library) = llvm_toolchain();
    let directory = tempfile::tempdir().unwrap();
    let thin = |name: &str, body: &str| {
        let source = directory.path().join(format!("{name}.ll"));
        let object = directory.path().join(format!("{name}.bc"));
        std::fs::write(&source, format!("target triple = \"x86_64-apple-macosx13.0.0\"\n{body}\n")).unwrap();
        run(Command::new(bin.join("opt")).args(["-module-summary", "-O2"]).arg(&source).arg("-o").arg(&object));
        std::fs::read(object).unwrap()
    };
    let main = thin(
        "main",
        "define weak i64 @f() noinline { ret i64 1 }\ndefine i64 @main() { %r = call i64 @f()\nret i64 %r }",
    );
    let strong = thin("strong", "define i64 @f() noinline { ret i64 2 }");
    let session = Session::open(&library).unwrap();
    for order in [[&main, &strong], [&strong, &main]] {
        let inputs: Vec<_> = order.iter().map(|bytes| NativeInput::new(bytes)).collect();
        let refs: Vec<_> = inputs.iter().collect();
        let generated = session
            .native_link(&refs, CompileOptions { threads: 1, cache_dir: None, backend: &[], tuning: None })
            .compile_liblto(&[b"_main"])
            .unwrap();
        let mut symbols = String::new();
        for (index, bytes) in generated.iter().enumerate() {
            let object = directory.path().join(format!("out{index}.o"));
            std::fs::write(&object, bytes).unwrap();
            symbols += &run(Command::new(bin.join("llvm-nm")).arg(&object));
        }
        assert!(symbols.lines().any(|line| line.ends_with(" T _f")), "{symbols}");
    }
}
