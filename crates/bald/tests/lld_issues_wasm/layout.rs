//! Output layout: debug addresses, sections, data segments and their
//! metadata.

use crate::{comdats, data_segment_sizes, function_bodies, setup};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_wasm_reader::sections;
use serde_json::json;
use std::process::Command;

/// The `DW_AT_low_pc` of the DIE named `function` in a `--debug-info` dump.
fn low_pc(dump: &str, function: &str) -> Option<u64> {
    let mut last = None;
    for line in dump.lines() {
        if line.contains("DW_TAG_") {
            last = None;
        } else if line.contains("DW_AT_low_pc") {
            let hex = line.split("(0x").nth(1)?.trim_end_matches(')');
            last = u64::from_str_radix(hex, 16).ok();
        } else if line.contains("DW_AT_name") && line.contains(&format!("(\"{function}\")")) {
            return last;
        }
    }
    None
}

/// LLD #43861: after linking, the DWARF addresses of a second function were
/// function-relative instead of offsets into the code section. Each
/// function's `DW_AT_low_pc` and line rows must be its body's offset from the
/// start of the code section.
#[test]
fn lld_43861_debug_addresses_are_code_section_offsets() {
    let Some(t) = setup(&["clang", "llvm-dwarfdump"]) else { return };
    let object = t.clang(
        "debug",
        "int foo(int arg) { int a = 1; { int b = 2; arg = b; } return arg + a; }\n\
         int bar(int arg) { int aa[arg]; char cc; (void)aa; (void)cc; return 0; }\n",
        &["-g"],
    );
    t.link_ok(&["--no-entry", "--export=foo", "--export=bar", &object, "-o", "out.wasm"]);
    let starts: Vec<u64> = function_bodies(&t.read("out.wasm")).iter().map(|(start, _)| *start as u64).collect();
    let dump = |what: &str| Command::new("llvm-dwarfdump").arg(what).arg(t.path("out.wasm")).checked_stdout();
    let info = dump("--debug-info");
    let foo = low_pc(&info, "foo").expect("foo low_pc");
    let bar = low_pc(&info, "bar").expect("bar low_pc");
    assert_ne!(foo, bar, "{info}");
    assert!(starts.contains(&foo) && starts.contains(&bar), "low_pc {foo:#x} {bar:#x}, bodies at {starts:x?}");
    let rows: Vec<u64> = dump("--debug-line")
        .lines()
        .filter_map(|line| line.strip_prefix("0x"))
        .filter_map(|line| u64::from_str_radix(line.split_whitespace().next()?, 16).ok())
        .collect();
    assert!(rows.contains(&foo) && rows.contains(&bar), "line rows {rows:x?} miss {foo:#x} or {bar:#x}");
}

/// LLD #54363: code using `data.drop` (bulk memory) needs a DataCount
/// section, but wasm-ld only writes one with shared memory, leaving an
/// invalid module. A passive segment's code must get one; a `data.drop` of an
/// active segment, whose index no relocation lets the linker renumber, must be
/// diagnosed rather than written into an invalid module.
#[test]
fn lld_54363_data_drop_gets_a_data_count_section() {
    let Some(t) = setup(&["llvm-mc", "yaml2obj"]) else { return };
    let passive = t.yaml(
        "passive",
        r#"--- !WASM
FileHeader:
  Version:         0x1
Sections:
  - Type:            TYPE
    Signatures:
      - Index:           0
        ParamTypes:      []
        ReturnTypes:     []
  - Type:            FUNCTION
    FunctionTypes:   [ 0 ]
  - Type:            DATACOUNT
    Count:           1
  - Type:            CODE
    Functions:
      - Index:           0
        Locals:          []
        Body:            FC09000B
  - Type:            DATA
    Segments:
      - SectionOffset:   3
        InitFlags:       1
        Content:         2A000000
  - Type:            CUSTOM
    Name:            linking
    Version:         2
    SymbolTable:
      - Index:           0
        Kind:            FUNCTION
        Name:            drop
        Flags:           [  ]
        Function:        0
    SegmentInfo:
      - Index:           0
        Name:            .data.blob
        Alignment:       0
        Flags:           [  ]
...
"#,
    );
    t.link_ok(&["--no-entry", "--export=drop", &passive, "-o", "out.wasm"]);
    let ids: Vec<u8> = sections(&t.read("out.wasm")).iter().map(|(id, _, _)| *id).collect();
    assert!(ids.contains(&12), "no DataCount section: {ids:?}");
    assert!(t.validates("out.wasm"));

    let active = t.mc(
        "drop",
        "  .globl drop\ndrop:\n  .functype drop () -> ()\n  data.drop 0\n  end_function\n\n\
         \x20 .section .data.blob,\"\",@\n  .globl blob\nblob:\n  .int32 42\n  .size blob, 4\n",
        &["-mattr=+bulk-memory"],
    );
    let out = t.link(&["--no-entry", "--export=drop", "--export=blob", &active, "-o", "out.wasm"]);
    assert!(!out.crashed(), "{}", out.stderr);
    if out.ok() {
        let ids: Vec<u8> = sections(&t.read("out.wasm")).iter().map(|(id, _, _)| *id).collect();
        assert!(ids.contains(&12), "no DataCount section: {ids:?}");
        assert!(t.validates("out.wasm"));
    } else {
        assert!(out.stderr.contains("drop.o"), "{}", out.stderr);
    }
}

/// LLD #127355: in a `-pie` link with a TLS object, code addressed a string
/// literal at `__memory_base + 8` while the data segment put it at offset 4.
#[test]
fn lld_127355_pie_with_tls_addresses_data_correctly() {
    let Some(t) = setup(&["clang"]) else { return };
    let tls = t.clang(
        "obj",
        "__thread int test = 10;\nvoid obj_func() { test = 1; }\n",
        &["-fPIC", "-matomics", "-mbulk-memory"],
    );
    let lib = t.clang(
        "lib",
        "extern void obj_func();\nconst char *str_func(const char *s) { return s; }\n\
         const char *lib_func() { obj_func(); return str_func(\"this is a string\"); }\n",
        &["-fPIC"],
    );
    t.link_ok(&["-pie", "--experimental-pic", "--no-entry", "--export=lib_func", &lib, &tls, "-o", "out.wasm"]);
    let read = "(p=>{const b=new Uint8Array(mem.buffer);let s='';for(;b[p];p++)s+=String.fromCharCode(b[p]);\
                return s})(e.lib_func())";
    assert_eq!(t.run("out.wasm", read), json!("this is a string"));
}

/// LLD #134809: with `--emit-relocs`, `.rodata.*` chunks in different COMDATs
/// are merged into one output segment, which the linking section then claims
/// for the first COMDAT alone (an assertion failure in LLD). A segment listed
/// in a COMDAT must hold only that COMDAT's data, and every COMDAT must keep
/// its data.
#[test]
fn lld_134809_emit_relocs_keeps_comdat_segments_apart() {
    let Some(t) = setup(&["llvm-mc"]) else { return };
    let object = t.mc(
        "comdats",
        "  .globl get_a\nget_a:\n  .functype get_a () -> (i32)\n  i32.const var_a\n  end_function\n\
         \x20 .globl get_b\nget_b:\n  .functype get_b () -> (i32)\n  i32.const var_b\n  end_function\n\
         \x20 .section .rodata.var_a,\"G\",@,grp_a,comdat\n  .weak var_a\nvar_a:\n  .int32 11\n  .size var_a, 4\n\
         \x20 .section .rodata.var_b,\"G\",@,grp_b,comdat\n  .weak var_b\nvar_b:\n  .int32 22\n  .size var_b, 4\n\
         \x20 .section .rodata.plain,\"\",@\n  .globl plain\nplain:\n  .int32 33\n  .size plain, 4\n",
        &[],
    );
    let args = ["--no-entry", "--emit-relocs", "--export=get_a", "--export=get_b", "--export=plain"];
    t.link_ok(&[&args[..], &[&object, "-o", "out.wasm"]].concat());
    let module = t.read("out.wasm");
    let sizes = data_segment_sizes(&module);
    let groups = comdats(&module);
    let names: Vec<&str> = groups.iter().map(|(name, _)| name.as_str()).collect();
    assert!(names.contains(&"grp_a") && names.contains(&"grp_b"), "{names:?}");
    for (group, members) in &groups {
        for (kind, index) in members {
            if *kind == 0 {
                assert_eq!(sizes[*index as usize], 4, "{group}'s segment {index} holds other data: {sizes:?}");
            }
        }
    }
}

/// LLD #146923: `-pie` with an `R_WASM_FUNCTION_INDEX_I32` in data against an
/// imported function crashes wasm-ld. The function index of an import is
/// known at link time, so the link should succeed.
#[test]
fn lld_146923_pie_function_index_in_data_for_an_import() {
    let Some(t) = setup(&["llvm-mc"]) else { return };
    let object = t.mc(
        "funcindex",
        "  .functype ext () -> ()\n  .section .data.slot,\"\",@\n  .globl slot\nslot:\n\
         \x20 .int32 ext@FUNCINDEX\n  .size slot, 4\n",
        &[],
    );
    let out = t.link(&[
        "--export-dynamic",
        "--experimental-pic",
        "--unresolved-symbols=import-dynamic",
        "-pie",
        "--no-entry",
        &object,
        "-o",
        "out.wasm",
    ]);
    assert!(out.ok(), "{:?}: {}", out.code, out.stderr);
    assert!(t.validates("out.wasm"));
    assert!(t.imports("out.wasm").contains(&"env.ext:function".to_owned()));
}

/// A function index in data is the one that calls use: in a shared library that
/// of the import, for a weak function that another module can replace. Taking
/// the address of an imported function as well does not take its index away.
#[test]
fn shared_function_index_in_data_is_that_of_calls() {
    let Some(t) = setup(&["llvm-mc"]) else { return };
    let object = t.mc(
        "funcindex_shared",
        "  .functype w () -> (i32)\n  .functype ext () -> (i32)\n  .functype use () -> (i32)\n\
         \x20 .section .text.w,\"\",@\n  .globl w\n  .weak w\n  .type w,@function\nw:\n  .functype w () -> (i32)\n\
         \x20 i32.const 1\n  end_function\n\
         \x20 .section .text.use,\"\",@\n  .globl use\n  .type use,@function\nuse:\n  .functype use () -> (i32)\n\
         \x20 call w\n  call ext\n  i32.add\n  end_function\n\
         \x20 .section .data.d,\"\",@\n  .globl d\n  .p2align 2\nd:\n\
         \x20 .ascii \"index\"\n  .int32 w@FUNCINDEX\n  .int32 ext@FUNCINDEX\n  .int32 ext\n  .size d, 17\n",
        &[],
    );
    let out =
        t.link(&["--export-all", "--experimental-pic", "--allow-undefined", "-shared", &object, "-o", "indices.wasm"]);
    assert!(out.ok(), "{:?}: {}", out.code, out.stderr);
    assert!(t.validates("indices.wasm"));
    let imports = t.imports("indices.wasm");
    let functions: Vec<_> = imports.iter().filter(|name| name.ends_with(":function")).collect();
    let index = |name: &str| functions.iter().position(|import| *import == name).unwrap() as u32;
    let bytes = std::fs::read(t.path("indices.wasm")).unwrap();
    let data = bytes.windows(5).rposition(|window| window == b"index").unwrap() + 5;
    let field = |at: usize| u32::from_le_bytes(bytes[data + at..data + at + 4].try_into().unwrap());
    assert_eq!((field(0), field(4)), (index("env.w:function"), index("env.ext:function")));
}
