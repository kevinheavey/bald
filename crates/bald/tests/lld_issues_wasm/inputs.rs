//! Malformed or unusual input objects: these must give a diagnostic, not a
//! crash or an invalid module.

use crate::setup;

/// LLD #61555: an object whose `name` section names a function twice is
/// rejected with only "function named more than once"; the diagnostic should
/// say which function (its index or names) is affected.
#[test]
#[ignore = "Bald shares LLD #61555: the duplicate-name error names neither the function index nor its names"]
fn lld_61555_duplicate_function_name_diagnostic_names_the_function() {
    let Some(t) = setup(&["yaml2obj"]) else { return };
    let object = t.yaml(
        "named",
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
    FunctionTypes:   [ 0, 0 ]
  - Type:            CODE
    Functions:
      - Index:           0
        Locals:          []
        Body:            0B
      - Index:           1
        Locals:          []
        Body:            0B
  - Type:            CUSTOM
    Name:            linking
    Version:         2
    SymbolTable:
      - Index:           0
        Kind:            FUNCTION
        Name:            first_fn
        Flags:           [ ]
        Function:        0
      - Index:           1
        Kind:            FUNCTION
        Name:            second_fn
        Flags:           [ ]
        Function:        1
  - Type:            CUSTOM
    Name:            name
    FunctionNames:
      - Index:           1
        Name:            second_fn
      - Index:           1
        Name:            dup_name
...
"#,
    );
    let out = t.link(&["--no-entry", "--export-all", &object, "-o", "out.wasm"]);
    assert!(out.failed(), "{:?}: {}", out.code, out.stderr);
    assert!(out.stderr.contains("named.o"), "{}", out.stderr);
    let detail = ["dup_name", "second_fn", "function 1", "index 1", "#1"];
    assert!(detail.iter().any(|d| out.stderr.contains(d)), "no function named in: {}", out.stderr);
}

/// LLD #63811: a function body holding only `end_function` with no
/// `.functype` (no local declarations) aborts wasm-ld with "malformed
/// uleb128"; it should be diagnosed rather than crash or yield an invalid
/// module.
#[test]
#[ignore = "Bald shares LLD #63811: it accepts the malformed body and writes a module that does not validate"]
fn lld_63811_function_body_without_functype_is_diagnosed() {
    let Some(t) = setup(&["llvm-mc"]) else { return };
    let object = t.mc(
        "answer",
        "    .section .text.make_answer,\"\",@\n    .globl make_answer\n    .type make_answer,@function\n\
         make_answer:\n    end_function\n",
        &[],
    );
    let out = t.link(&["--no-entry", "--export=make_answer", &object, "-o", "out.wasm"]);
    assert!(!out.crashed(), "{}", out.stderr);
    if out.ok() {
        assert!(t.validates("out.wasm"), "Bald wrote an invalid module from a malformed body");
    } else {
        assert!(out.stderr.contains("answer.o"), "{}", out.stderr);
    }
}

/// LLD #235251: an object whose function section declares functions but which
/// has no code section crashes wasm-ld; it should be reported as invalid.
#[test]
fn lld_235251_function_section_without_code_section_is_an_error() {
    let Some(t) = setup(&["yaml2obj"]) else { return };
    let object = t.yaml(
        "nocode",
        r#"--- !WASM
FileHeader:
  Version:         0x1
Sections:
  - Type:            TYPE
    Signatures:
      - Index:           0
        ParamTypes:      []
        ReturnTypes:     [ I32 ]
  - Type:            FUNCTION
    FunctionTypes:   [ 0, 0 ]
  - Type:            CUSTOM
    Name:            linking
    Version:         2
    SymbolTable:
      - Index:           0
        Kind:            FUNCTION
        Name:            entry
        Flags:           [ ]
        Function:        0
      - Index:           1
        Kind:            FUNCTION
        Name:            target
        Flags:           [ ]
        Function:        1
"#,
    );
    let out = t.link(&["--no-entry", "--export=entry", &object, "-o", "out.wasm"]);
    assert!(out.failed(), "{:?}: {}", out.code, out.stderr);
    assert!(out.stderr.contains("nocode.o"), "{}", out.stderr);
}

/// LLD #239389: an object without a symbol table that exports an imported
/// function crashes wasm-ld (since LLVM 20); the link must not crash, and
/// whatever it writes must validate.
#[test]
fn lld_239389_export_of_imported_function_without_symbol_table() {
    let Some(t) = setup(&["yaml2obj"]) else { return };
    let object = t.yaml(
        "exp",
        r#"--- !WASM
FileHeader:
  Version:         0x1
Sections:
  - Type:            TYPE
    Signatures:
      - Index:           0
        ParamTypes:      []
        ReturnTypes:     []
  - Type:            IMPORT
    Imports:
      - Module:          env
        Field:           g
        Kind:            FUNCTION
        SigIndex:        0
  - Type:            FUNCTION
    FunctionTypes:   [ 0 ]
  - Type:            EXPORT
    Exports:
      - Name:            f
        Kind:            FUNCTION
        Index:           0
  - Type:            CODE
    Functions:
      - Index:           1
        Locals:          []
        Body:            0B
  - Type:            CUSTOM
    Name:            linking
    Version:         2
"#,
    );
    let out = t.link(&["--no-entry", &object, "-o", "out.wasm"]);
    assert!(!out.crashed(), "{}", out.stderr);
    if out.ok() {
        assert!(t.validates("out.wasm"));
    } else {
        assert!(out.stderr.contains("exp.o"), "{}", out.stderr);
    }
}

/// LLD #243353: an element segment naming a function index past the
/// object's function count makes wasm-ld write out of bounds; it should be
/// an error.
#[test]
fn lld_243353_element_function_index_out_of_range_is_an_error() {
    let Some(t) = setup(&["yaml2obj"]) else { return };
    for index in [70, 100000] {
        let object = t.yaml(
            &format!("elem{index}"),
            &format!(
                r#"--- !WASM
FileHeader:
  Version:         0x1
Sections:
  - Type:            TYPE
    Signatures:
      - Index:           0
        ParamTypes:      []
        ReturnTypes:     []
  - Type:            IMPORT
    Imports:
      - Module:          env
        Field:           __indirect_function_table
        Kind:            TABLE
        Table:
          Index:           0
          ElemType:        FUNCREF
          Limits:
            Minimum:         0x2
  - Type:            FUNCTION
    FunctionTypes:   [ 0 ]
  - Type:            ELEM
    Segments:
      - Offset:
          Opcode:          I32_CONST
          Value:           1
        Functions:       [ {index} ]
  - Type:            CODE
    Functions:
      - Index:           0
        Locals:          []
        Body:            0B
  - Type:            CUSTOM
    Name:            linking
    Version:         2
    SymbolTable:
      - Index:           0
        Kind:            FUNCTION
        Name:            f
        Flags:           [  ]
        Function:        0
...
"#
            ),
        );
        let out = t.link(&["--no-entry", "--export-all", &object, "-o", "out.wasm"]);
        assert!(out.failed(), "{index}: {:?}: {}", out.code, out.stderr);
        assert!(out.stderr.contains(&object), "{}", out.stderr);
    }
}

/// A custom section named `name` holding `payload`.
fn custom(name: &str, payload: &[u8]) -> Vec<u8> {
    let mut body = vec![name.len() as u8];
    body.extend_from_slice(name.as_bytes());
    body.extend_from_slice(payload);
    assert!(body.len() < 128);
    let mut section = vec![0, body.len() as u8];
    section.extend(body);
    section
}

/// LLD #243368: a `dylink.0` or `linking` subsection whose size runs past the
/// end of its section makes the reader read out of bounds; it should be
/// diagnosed.
#[test]
fn lld_243368_oversized_subsections_are_diagnosed() {
    let Some(t) = setup(&[]) else { return };
    let header = b"\0asm\x01\0\0\0";
    // MEM_INFO, then a RUNTIME_PATH subsection claiming 0x70 bytes and five
    // paths where it has 8 bytes and one.
    let dylink = custom("dylink.0", &[&[1, 4, 0, 0, 0, 0, 5, 0x70, 5, 6][..], b"/a/b/c"].concat());
    // A symbol table subsection claiming 0x70 bytes holding a defined data
    // symbol cut off after its name.
    let linking = custom("linking", &[&[2, 8, 0x70, 1, 1, 0, 3][..], b"abc"].concat());
    for (file, section) in [("dylink.wasm", dylink), ("linking.o", linking)] {
        let input = t.bytes(file, &[&header[..], &section].concat());
        let out = t.link(&["--no-entry", "--export-all", &input, "-o", "out.wasm"]);
        assert!(out.failed(), "{file}: {:?}: {}", out.code, out.stderr);
        assert!(out.stderr.contains(file), "{}", out.stderr);
    }
}
