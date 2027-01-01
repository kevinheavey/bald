//! Compare AT, FLAGS and partial-link FLAGS across both frontends and
//! widths. Names built directly in the AST also cover embedded NUL and
//! invalid UTF-8, independent of what the expression lexer admits.
use bald_elf_abi::layout::ElfClass;
use bald_layout_script_phdr_expr::{ScriptContext, evaluate, evaluate_partial_flags};
use bald_script_env::BaseEnv;
use bald_script_expr::Expr;
use std::cell::RefCell;

struct Inputs(bool);

impl BaseEnv for Inputs {
    fn lld(&self) -> bool {
        self.0
    }
    fn dot(&self) -> u64 {
        0x400123
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        if name == b"chosen" {
            Some(5)
        } else if name.len() == 3 && name[0] == b'_' && name[2] == 0 && name[1] & 1 == 0 {
            Some(0x1_0000_0000 + u64::from(name[1]))
        } else {
            None
        }
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        (name == b".text").then_some((0x400000, 12))
    }
    fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
        (name == b"FLASH").then_some((0x800000, 65536))
    }
    fn headers_size(&self) -> u64 {
        64
    }
    fn max_page_size(&self) -> u64 {
        4096
    }
    fn common_page_size(&self) -> u64 {
        1024
    }
}

fn parts(
    expr: &Expr,
    inputs: &Inputs,
    width: ElfClass,
    context: Option<ScriptContext<'_>>,
) -> [Result<u64, String>; 3] {
    let display = |r: bald_error_core::Result<u64>| r.map_err(|e| format!("{:?}: {e}", e.kind()));
    [
        display(evaluate::<false>(expr, inputs, width, context)),
        display(evaluate::<true>(expr, inputs, width, context)),
        display(evaluate_partial_flags(expr, inputs, width, context)),
    ]
}

fn main() {
    for lld in [false, true] {
        let inputs = Inputs(lld);
        for width in [ElfClass::Elf32, ElfClass::Elf64] {
            let sections = bald_script_parse::parse_linking_for(
                "chosen = 5; MEMORY { FLASH : ORIGIN = chosen * 0x200000, LENGTH = 65536 } SECTIONS { .text : { BYTE(1) } }",
                None, false, lld,
            ).unwrap().sections.unwrap();
            let warnings = RefCell::new(Vec::new());
            let context = Some(ScriptContext { source: &sections, warnings: Some(&warnings) });
            for text in [
                "0x100000005",
                "chosen",
                "unknown",
                "DEFINED(chosen)",
                "ADDR(.text)",
                "SIZEOF(.text)",
                "ORIGIN(FLASH)",
                "LENGTH(FLASH)",
                "ORIGIN(missing)",
                "LENGTH(missing)",
                "SIZEOF_HEADERS",
                "ALIGN(0x1000)",
                "ALIGN(., 0x1000)",
                "0 ? . : 5",
                "1 / 0",
                "1 ? 3 : (1 / 0)",
            ] {
                let expr = match bald_script_parse::parse_expression_for(text, lld) {
                    Ok(expr) => expr,
                    Err(e) => {
                        assert!(text.contains("1 / 0"));
                        println!("{lld} {width:?} {text} parse {:?} {:?}", e.kind(), e.to_string());
                        continue;
                    }
                };
                let result = parts(&expr, &inputs, width, context);
                if text == "0x100000005" {
                    assert_eq!(result[0], Ok(if width == ElfClass::Elf32 { 5 } else { 0x1_0000_0005 }));
                    assert_eq!(result[1], Ok(0x1_0000_0005));
                    assert_eq!(result[2], result[1]);
                }
                println!("{lld} {width:?} {text} {result:?} {:?}", warnings.borrow());
            }
            for byte in 0..=255u8 {
                let name = [b'_', byte, 0];
                let expr = Expr::Sym(name.as_slice().into());
                let flags = parts(&expr, &inputs, width, None);
                let defined = parts(&Expr::Defined(name.as_slice().into()), &inputs, width, None);
                if byte & 1 == 0 {
                    assert_eq!(defined[0], Ok(1));
                    assert_eq!(defined[1], Ok(u64::from(!lld)));
                    assert_eq!(flags[1].is_err(), lld);
                } else if !lld {
                    assert_eq!(flags[1], Ok(0));
                    assert!(flags[2].is_err());
                }
                println!("{lld} {width:?} {byte} {flags:?} {defined:?}");
            }
        }
    }
}
