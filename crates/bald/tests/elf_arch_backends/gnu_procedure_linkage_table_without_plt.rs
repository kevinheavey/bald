#![cfg(target_os = "linux")]
//! `_PROCEDURE_LINKAGE_TABLE_` in a link without PLT entries. GNU ld 2.44
//! makes the symbol with the dynamic sections: a static link reports it
//! undefined, and a library or PIE has it where the empty `.plt` was, ahead
//! of `.text`. The symbol is absolute, so that it does not label the code there
//! as an object. SPARC has its writable `.plt` ahead of `.data`.

use crate::support::Case;

#[test]
fn procedure_linkage_table_symbol_needs_dynamic_sections_not_entries() {
    let case = &Case::new();
    for (triple, emulation) in [("riscv64-linux-gnu", "elf64lriscv"), ("loongarch64-linux-gnu", "elf64loongarch")] {
        let plain = case.asm(triple, "plain", ".globl _start\n_start: nop\n");
        let strong = case.asm(
            triple,
            "strong",
            ".globl _start\n_start: nop\n.data\n.globl word\nword: .quad _PROCEDURE_LINKAGE_TABLE_\n",
        );
        let weak = case.asm(
            triple,
            "weak",
            ".globl _start\n_start: nop\n.data\n.weak _PROCEDURE_LINKAGE_TABLE_\n.quad _PROCEDURE_LINKAGE_TABLE_\n",
        );
        for args in [
            &["--defsym=x=_PROCEDURE_LINKAGE_TABLE_", &*plain][..],
            &["--defsym=x=_PROCEDURE_LINKAGE_TABLE_+0", &plain],
            &[&strong],
        ] {
            let out = case.run("ld", &[&["-m", emulation, "-o", "static"], args].concat());
            assert!(!out.status.success(), "{triple} {args:?}");
            let message = String::from_utf8_lossy(&out.stderr);
            assert!(message.contains("_PROCEDURE_LINKAGE_TABLE_"), "{message}");
        }
        case.link("ld", &["-m", emulation, &weak, "-o", "static"]);
        for mode in ["-shared", "-pie"] {
            let expression = "--defsym=x=_PROCEDURE_LINKAGE_TABLE_+0";
            let alias = "--defsym=y=_PROCEDURE_LINKAGE_TABLE_";
            case.link("ld", &["-m", emulation, mode, expression, alias, &strong, "-o", "dynamic"]);
            let text = crate::support::symbol(&case.dir, "dynamic", "_start");
            for name in ["x", "y"] {
                assert_eq!(crate::support::symbol(&case.dir, "dynamic", name), text, "{triple} {mode} {name}");
            }
            let symbols = case.readelf(&["-sW"], "dynamic");
            let table = symbols.lines().find(|line| line.ends_with(" _PROCEDURE_LINKAGE_TABLE_")).unwrap();
            assert!(table.contains(" ABS "), "{table}");
            let relocations = case.readelf(&["-rW"], "dynamic");
            assert!(relocations.contains(&format!("RELATIVE                  {text:x}")), "{relocations}");
        }
    }
}

#[test]
fn sparc_has_the_symbol_at_the_data() {
    let case = &Case::new();
    let source = ".globl _start\n_start: nop\n.data\n.globl word\nword: .xword 1\n";
    let object = case.asm("sparcv9-linux-gnu", "data", source);
    let expression = "--defsym=x=_PROCEDURE_LINKAGE_TABLE_+0";
    let alias = "--defsym=y=_PROCEDURE_LINKAGE_TABLE_";
    case.link("ld", &["-m", "elf64_sparc", "-shared", expression, alias, &object, "-o", "library"]);
    let word = crate::support::symbol(&case.dir, "library", "word");
    for name in ["x", "y", "_PROCEDURE_LINKAGE_TABLE_"] {
        assert_eq!(crate::support::symbol(&case.dir, "library", name), word, "{name}");
    }
}
