//! LTO issues on 32-bit Arm.

use crate::support::{Case, stderr, symbol};

/// LLD #127284: a ThinLTO archive member (`__divmoddi4`) referenced only by
/// a native archive member (`__aeabi_ldivmod`) that is itself pulled in by a
/// libcall LTO code generation emits. LLD turns `__divmoddi4` into an
/// absolute zero and the `bl` goes to address 0; the link must either define
/// it properly or report it undefined.
#[test]
fn lld_127284_post_lto_libcall_reference_is_not_absolute_zero() {
    let Some(c) = Case::new(&["clang", "llvm-ar", "llvm-readelf"]) else { return };
    let target = "armv7-none-eabi";
    let lto = ["-O2", "-flto=thin"];
    let Some(main) = c.clang(target, "main.c", "volatile long long a, b, r;\nvoid _start(void) { r = a / b; }\n", &lto)
    else {
        return;
    };
    let ldivmod = ".syntax unified\n.text\n.globl __aeabi_ldivmod\n.type __aeabi_ldivmod,%function\n\
                   __aeabi_ldivmod:\n  push {r6, lr}\n  bl __divmoddi4\n  pop {r6, pc}\n";
    let Some(ldivmod) = c.clang(target, "ldivmod.s", ldivmod, &[]) else { return };
    let divmod = "long long __divmoddi4(long long a, long long b, long long *rem) { *rem = a; return a + b; }\n";
    let Some(divmod) = c.clang(target, "divmoddi4.c", divmod, &lto) else { return };
    let archive = c.path("lib.a");
    let ar = std::process::Command::new("llvm-ar").arg("rcs").arg(&archive).args([&ldivmod, &divmod]).output().unwrap();
    assert!(ar.status.success(), "{}", stderr(&ar));

    let out = c.path("out");
    let result = c.link(&["-e", "_start", "-o", out.to_str().unwrap()], &[&main, &archive]);
    if !result.status.success() {
        assert!(stderr(&result).contains("__divmoddi4"), "{}", stderr(&result));
        return;
    }
    let symbol = symbol(&out, "__divmoddi4").expect("__divmoddi4 defined");
    assert!(symbol.ndx != "ABS" && symbol.ndx != "UND" && symbol.value != 0, "__divmoddi4 is {:?}", symbol.ndx);
}

/// LLD #137219: a ThinLTO armv8.2-a object linked with a thumbv7 bitcode
/// object. Mixing Arm architecture versions is fine, but LLD reports
/// "Linking two modules of different target triples", an error under
/// --fatal-warnings.
#[test]
#[ignore = "Bald has this bug (LLD #137219): warns about different target triples (and exits 0 despite --fatal-warnings)"]
fn lld_137219_thumb_and_armv8_2_bitcode_link_without_triple_warning() {
    let Some(c) = Case::new(&["clang"]) else { return };
    let Some(dotprod) = c.compile(
        "clang",
        &["-flto=thin", "-target", "armv8.2-unknown-linux-android26", "-march=armv8.2-a+dotprod"],
        "dotprod.c",
        "int test_func() { return 0; }\n",
        &[],
    ) else {
        return;
    };
    let Some(test) = c.compile(
        "clang",
        &["-emit-llvm", "-target", "armv7-unknown-linux-android26", "-mthumb"],
        "test.c",
        "extern int test_func();\nint main(int argc, char **argv) { return test_func(); }\n",
        &[],
    ) else {
        return;
    };
    let result = c.link(&["-shared", "--fatal-warnings", "-o", "test1.so"], &[&dotprod, &test]);
    let stderr = stderr(&result);
    assert!(result.status.success() && !stderr.contains("target triples"), "{stderr}");
}
