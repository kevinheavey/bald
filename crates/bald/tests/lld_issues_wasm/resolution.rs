//! Symbol resolution, exports, imports and driver options.

use crate::{IR_HEADER, setup};
use bald_test_support_wasm_reader::sections;
use serde_json::json;

/// LLD #39710: a reference to an undefined `extern int foo` was silently
/// resolved to address 0. Without an undefined-symbol policy that allows it,
/// the link must fail naming `foo`, for objects and for bitcode.
#[test]
fn lld_39710_undefined_extern_data_is_an_error() {
    let Some(t) = setup(&["clang"]) else { return };
    let source = "extern int foo;\nint main(void) { foo++; return foo; }\n";
    let object = t.clang("data", source, &[]);
    let bitcode = t.clang("data_lto", source, &["-flto"]);
    for input in [object, bitcode] {
        let out = t.link(&[&input, "-o", "out.wasm", "--entry=main", "--no-gc-sections", "--export-dynamic"]);
        assert!(out.failed(), "{input}: {:?}: {}", out.code, out.stderr);
        assert!(out.stderr.contains("undefined symbol: foo"), "{input}: {}", out.stderr);
    }
}

/// LLD #41071: in a `--shared` link, a global defined in one object and used
/// from another was still imported as `GOT.mem.foo` instead of being resolved
/// locally.
#[test]
fn lld_41071_shared_link_resolves_local_data_without_got_import() {
    let Some(t) = setup(&["clang"]) else { return };
    let a = t.clang("a", "int foo = '!';\nint get_foo_a() { return foo; }\n", &["-fpic"]);
    let b = t.clang("b", "extern int foo;\nint get_foo_b() { return foo; }\n", &["-fpic"]);
    t.link_ok(&[
        "--experimental-pic",
        "--import-memory",
        "--shared",
        "--no-entry",
        &a,
        &b,
        "-o",
        "out.wasm",
        "--export",
        "get_foo_a",
        "--export",
        "get_foo_b",
    ]);
    let imports = t.imports("out.wasm");
    assert!(!imports.iter().any(|i| i.starts_with("GOT.mem.")), "{imports:?}");
    assert_eq!(t.run("out.wasm", "[e.get_foo_a(),e.get_foo_b()]"), json!([33, 33]));
}

/// LLD #44867: a `static` function with `export_name("yellow")` is not
/// exported; the object marks it exported, so the module should export it
/// as `yellow` even though the C symbol is local.
#[test]
fn lld_44867_export_name_on_static_function_is_exported() {
    let Some(t) = setup(&["clang"]) else { return };
    let object = t.clang(
        "export",
        "__attribute__((export_name(\"yellow\"))) static int green(void) { return 7; }\n\
         int keep(void) { return 0; }\n",
        &[],
    );
    t.link_ok(&["--no-entry", "--export=keep", &object, "-o", "out.wasm"]);
    let exports = t.exports("out.wasm");
    assert!(exports.contains(&"yellow".to_owned()), "{exports:?}");
    assert_eq!(t.run("out.wasm", "e.yellow()"), json!(7));
}

/// LLD #60806: wasm-ld documents `--unresolved-symbols=ignore-all` as
/// resolving undefined symbols to zero, but the address of an undefined
/// function becomes a table slot holding a trap stub instead of null.
#[test]
fn lld_60806_ignore_all_function_address_is_null() {
    let Some(t) = setup(&["clang"]) else { return };
    let object = t.clang(
        "address",
        "extern void undefined_func(void);\nvoid *addr(void) { return (void *)&undefined_func; }\n",
        &["-O2"],
    );
    t.link_ok(&["--no-entry", "--export=addr", "--unresolved-symbols=ignore-all", &object, "-o", "out.wasm"]);
    assert_eq!(t.run("out.wasm", "e.addr()"), json!(0));
}

/// LLD #62931: build systems pass `-soname` (single dash, joined or
/// separate); wasm-ld should accept it rather than fail with "unknown
/// argument".
#[test]
fn lld_62931_soname_spellings_are_accepted() {
    let Some(t) = setup(&["clang"]) else { return };
    let object = t.clang("so", "int f(void) { return 1; }\n", &[]);
    for spelling in [&["-soname=libfoo.so"][..], &["--soname=libfoo.so"], &["-soname", "libfoo.so"]] {
        let args = [&["--no-entry", "--export=f"][..], spelling, &[&object, "-o", "out.wasm"]].concat();
        let out = t.link(&args);
        assert!(out.ok(), "{spelling:?}: {}", out.stderr);
        assert!(t.exports("out.wasm").contains(&"f".to_owned()), "{spelling:?}");
    }
}

/// LLD #63207: single-dash `-shared` should make a shared module, which
/// needs no entry point, rather than being ignored and demanding `main`.
#[test]
fn lld_63207_single_dash_shared_needs_no_entry() {
    let Some(t) = setup(&["clang"]) else { return };
    let object = t.clang("lib", "int f(void) { return 1; }\n", &["-fpic"]);
    t.link_ok(&["-shared", "--experimental-pic", &object, "-o", "out.wasm"]);
    let module = t.read("out.wasm");
    assert!(sections(&module).iter().any(|(id, name, _)| *id == 0 && name == "dylink.0"), "not a shared module");
    assert!(t.validates("out.wasm"));
}

/// LLD #198509: an imported table whose symbol lacks
/// `WASM_SYM_EXPLICIT_NAME` takes its name from the import (per the tool
/// conventions), yet wasm-ld reports "undefined symbol: table" where the same
/// object with an explicit name links.
#[test]
fn lld_198509_table_import_without_explicit_name_links() {
    let Some(t) = setup(&["yaml2obj"]) else { return };
    let yaml = |flags: &str| {
        format!(
            r#"--- !WASM
FileHeader:
  Version:         0x1
Sections:
  - Type:            TYPE
    Signatures:
      - Index:           0
        ParamTypes:
          - EXTERNREF
        ReturnTypes:     []
  - Type:            IMPORT
    Imports:
      - Module:          env
        Field:           __linear_memory
        Kind:            MEMORY
        Memory:
          Minimum:         0x0
      - Module:          env
        Field:           table
        Kind:            TABLE
        Table:
          Index:           0
          ElemType:        EXTERNREF
          Limits:
            Minimum:         0x1
  - Type:            FUNCTION
    FunctionTypes:   [ 0 ]
  - Type:            CODE
    Relocations:
      - Type:            R_WASM_TABLE_NUMBER_LEB
        Index:           1
        Offset:          0x8
    Functions:
      - Index:           0
        Locals:          []
        Body:            410020002680808080000B
  - Type:            CUSTOM
    Name:            linking
    Version:         2
    SymbolTable:
      - Index:           0
        Kind:            FUNCTION
        Name:            insert
        Flags:           [  ]
        Function:        0
      - Index:           1
        Kind:            TABLE
        Name:            table
        Flags:           [ {flags} ]
        Table:           0
...
"#
        )
    };
    // The explicitly named form links; the implicit one must too.
    let explicit = t.yaml("explicit", &yaml("UNDEFINED, EXPLICIT_NAME"));
    t.link_ok(&["--no-entry", "--export", "insert", &explicit, "-o", "explicit.wasm"]);
    let implicit = t.yaml("implicit", &yaml("UNDEFINED"));
    t.link_ok(&["--no-entry", "--export", "insert", &implicit, "-o", "out.wasm"]);
    assert!(t.imports("out.wasm").contains(&"env.table:table".to_owned()));
}

/// LLD #239377: an undefined function listed as a constructor (an
/// `.init_array` entry) crashes wasm-ld; it should be reported as an
/// undefined symbol, and imported under `--allow-undefined`.
#[test]
fn lld_239377_undefined_constructor_is_reported() {
    let Some(t) = setup(&["llvm-mc"]) else { return };
    let object =
        t.mc("ctor", "  .functype ctor () -> ()\n\n  .section .init_array,\"\",@\n  .p2align 2\n  .int32 ctor\n", &[]);
    let out = t.link(&["--no-entry", "-o", "out.wasm", &object]);
    assert!(out.failed(), "{:?}: {}", out.code, out.stderr);
    assert!(out.stderr.contains("undefined symbol: ctor"), "{}", out.stderr);
    t.link_ok(&["--no-entry", "--allow-undefined", "-o", "allowed.wasm", &object]);
    assert!(t.validates("allowed.wasm"));
    assert!(t.imports("allowed.wasm").contains(&"env.ctor:function".to_owned()));
    // PIC output imports it too, strong under import-dynamic or weak: the
    // constructors call it, where an address alone would have no index.
    let weak = t.mc(
        "weak_ctor",
        "  .functype ctor () -> ()\n  .weak ctor\n\n  .section .init_array,\"\",@\n  .p2align 2\n  .int32 ctor\n",
        &[],
    );
    let cases = [(&object, "--unresolved-symbols=import-dynamic"), (&weak, "--experimental-pic")];
    for (i, (input, policy)) in cases.into_iter().enumerate() {
        let out = format!("pic{i}.wasm");
        for mode in ["-pie", "-shared"] {
            t.link_ok(&["--no-entry", "--experimental-pic", mode, policy, "-o", &out, input]);
            assert!(t.validates(&out), "{mode} {policy}");
            assert!(t.imports(&out).contains(&"env.ctor:function".to_owned()), "{mode} {policy}");
        }
    }
}

/// LLD #242316 (case 2): `--wrap=f` sends `f()` calls to a `__wrap_f(i32)`
/// without checking the signature, so the module does not validate. Like any
/// other mismatched direct call it should get a diagnostic and a valid
/// module (a trapping stub), or fail to link.
#[test]
fn lld_242316_wrap_of_another_signature_keeps_the_module_valid() {
    let Some(t) = setup(&["llc"]) else { return };
    let caller = t.ir(
        "caller",
        &format!("{IR_HEADER}define void @f() {{\n  ret void\n}}\n\ndefine void @_start() {{\n  call void @f()\n  ret void\n}}\n"),
        true,
    );
    let wrapper = t.ir("wrapper", &format!("{IR_HEADER}define void @__wrap_f(i32 %x) {{\n  ret void\n}}\n"), true);
    let out = t.link(&[&caller, &wrapper, "--wrap=f", "-o", "out.wasm"]);
    assert!(!out.crashed(), "{}", out.stderr);
    if out.ok() {
        assert!(t.validates("out.wasm"), "--wrap produced an invalid module; stderr: {}", out.stderr);
        assert!(out.stderr.contains("__wrap_f") || out.stderr.contains("signature"), "{}", out.stderr);
    }
}
