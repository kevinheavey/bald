//! Links with LLVM bitcode inputs.

use crate::{IR_HEADER, function_bodies, setup};
use bald_test_support_wasm_reader::{leb, section};
use serde_json::json;

/// LLD #53544: linking a program built with `-fsanitize=cfi -flto
/// -fvisibility=hidden` that calls through a function pointer crashes in LTO
/// code generation. The crash is LLVM's: its type-test lowering gives each
/// checked function a fixed table index (`wasm.index`), which the wasm object
/// writer cannot encode (and the object format has no way to ask the linker
/// for). CFI cannot work for wasm until LLVM supports that, so the link must
/// fail with a diagnostic saying so rather than crash.
#[test]
fn lld_53544_cfi_lto_link_is_diagnosed_not_crashed() {
    let Some(t) = setup(&["clang"]) else { return };
    let object = t.clang(
        "cfi",
        "void custom_function() { }\n\
         int main() { void (*funcPtr) () = custom_function; funcPtr(); return 0; }\n",
        &["-flto", "-fsanitize=cfi", "-fvisibility=hidden"],
    );
    let out = t.link(&["--entry=main", &object, "-o", "out.wasm"]);
    assert!(!out.crashed(), "link crashed: {}", out.stderr);
    if out.ok() {
        assert!(t.validates("out.wasm"));
    } else {
        assert!(out.stderr.contains("-fsanitize=cfi"), "{}", out.stderr);
        assert!(out.stderr.contains("custom_function"), "{}", out.stderr);
    }
}

/// LLD #93446: `extern void *__stack_pointer __attribute__((address_space(1)))`
/// links without LTO but with LTO fails "symbol type mismatch:
/// __stack_pointer" (global vs data). Both should link and read the same
/// global.
#[test]
fn lld_93446_lto_address_space_global_reference() {
    let Some(t) = setup(&["clang"]) else { return };
    let source = "extern void *__stack_pointer __attribute__((address_space(1)));\n\
                  int get(void) { return (int)__stack_pointer; }\n";
    let object = t.clang("sp", source, &[]);
    let bitcode = t.clang("sp_lto", source, &["-flto"]);
    t.link_ok(&["--no-entry", "--export=get", &object, "-o", "plain.wasm"]);
    t.link_ok(&["--no-entry", "--export=get", &bitcode, "-o", "lto.wasm"]);
    let expected = t.run("plain.wasm", "e.get()");
    assert_ne!(expected, json!(0));
    assert_eq!(t.run("lto.wasm", "e.get()"), expected);
}

/// LLD #109443: a bitcode function with `"target-cpu"="mvp"` still got
/// on-by-default features in LTO code generation: its `call_indirect` used
/// the reference-types encoding of the table operand. The table operand must
/// be the single MVP zero byte, and reference-types must not be used.
#[test]
fn lld_109443_lto_honours_target_cpu_mvp() {
    let Some(t) = setup(&["llvm-as"]) else { return };
    let bitcode = t.ir(
        "mvp",
        &format!(
            "{IR_HEADER}define void @foo(ptr %a) #0 {{\n  call void %a()\n  ret void\n}}\n\n\
             attributes #0 = {{ \"target-cpu\"=\"mvp\" }}\n"
        ),
        false,
    );
    t.link_ok(&[&bitcode, "-o", "out.wasm", "--no-entry", "--export", "foo"]);
    let module = t.read("out.wasm");
    let features = section(&module, 0, "target_features");
    assert!(!features.windows(15).any(|w| w == b"reference-types"), "reference-types used");
    let bodies = function_bodies(&module);
    let body =
        bodies.iter().map(|(_, body)| body).find(|body| body.contains(&0x11)).expect("a function with call_indirect");
    // No locals; `local.get 0` then `call_indirect`.
    assert_eq!(&body[..4], &[0x00, 0x20, 0x00, 0x11], "{body:x?}");
    let mut at = 4;
    leb(body, &mut at);
    assert_eq!(body[at], 0x00, "call_indirect table operand is not the MVP zero byte: {body:x?}");
}

/// LLD #242316 (case 1): `--wrap=f` where `f` is known only from bitcode
/// leaves `__wrap_f` without a signature, and the link crashes. It should
/// report `__wrap_f` undefined, or import it under `--import-undefined`.
#[test]
fn lld_242316_lto_wrap_of_bitcode_only_function() {
    let Some(t) = setup(&["llvm-as"]) else { return };
    let bitcode = t.ir(
        "wrap",
        &format!("{IR_HEADER}declare void @f()\n\ndefine void @_start() {{\n  call void @f()\n  ret void\n}}\n"),
        false,
    );
    let out = t.link(&[&bitcode, "--wrap=f", "-o", "out.wasm"]);
    assert!(out.failed(), "{:?}: {}", out.code, out.stderr);
    assert!(out.stderr.contains("undefined symbol: __wrap_f"), "{}", out.stderr);
    t.link_ok(&[&bitcode, "--wrap=f", "--import-undefined", "-o", "imported.wasm"]);
    assert!(t.validates("imported.wasm"));
    assert!(t.imports("imported.wasm").contains(&"env.__wrap_f:function".to_owned()));
}
