//! Sections that share an output section, or one folded copy, keep the
//! strictest alignment any of them asked for, in whatever order they come.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use std::fmt::Write;

const ORDERS: [[u64; 3]; 6] = [[16, 32, 64], [16, 64, 32], [32, 16, 64], [32, 64, 16], [64, 16, 32], [64, 32, 16]];

#[test]
fn folded_functions_keep_the_strictest_alignment() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    for order in ORDERS {
        // Any place that satisfies a laxer copy alone must show.
        for before in [16, 32, 48] {
            let mut source = format!(".section .text.f,\"ax\"\n.balign 64\n.skip {before}, 0x90\n");
            for align in order {
                write!(
                    source,
                    ".section .text.f{align},\"ax\"\n.balign {align}\n.globl f{align}\n.type f{align}, @function\n\
                     f{align}: mov $42, %eax\nret\n.size f{align}, .-f{align}\n"
                )
                .unwrap();
            }
            let object = t.obj("folded", &source);
            for linker in ["ld.bfd", "ld.lld"] {
                t.link_ok(&t.bald(linker), &["--icf=all", "entry.o", &object]);
                let symbols = t.symbols();
                let context = format!("{linker} {order:?} after {before} bytes: {symbols:x?}");
                assert!(symbols["f16"] == symbols["f32"] && symbols["f32"] == symbols["f64"], "{context}");
                assert_eq!(symbols["f64"] % 64, 0, "{context}");
            }
        }
    }
}

#[test]
fn joined_sections_keep_the_strictest_alignment() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    // Name, flags, type and, for constants merged by content, whether each
    // section's entries are as long as its alignment.
    let kinds = [
        ("k", ".rodata.cst", "aM", "progbits", true),
        ("s", ".rodata.str", "aMS", "progbits", false),
        ("r", ".rodata.r", "a", "progbits", false),
        ("w", ".data.w", "aw", "progbits", false),
        ("b", ".bss.b", "aw", "nobits", false),
    ];
    for order in ORDERS {
        // By themselves, so that no other kind's alignment stands in.
        for (label, name, flags, kind, sized) in kinds {
            let mut source = String::new();
            for align in order {
                let entry = match (sized, flags) {
                    (true, _) => format!(",{align}"),
                    (_, "aMS") => ",1".to_owned(),
                    _ => String::new(),
                };
                let body = match kind {
                    "nobits" => ".skip 1".to_owned(),
                    _ if sized => format!(".fill {align}, 1, {align}"),
                    _ => format!(".asciz \"{label}{align}\""),
                };
                write!(
                    source,
                    ".section {name}{align},\"{flags}\",@{kind}{entry}\n.balign {align}\n.globl {label}{align}\n{label}{align}: {body}\n"
                )
                .unwrap();
            }
            let object = t.obj("joined", &source);
            for linker in ["ld.bfd", "ld.lld"] {
                // One thread takes all the sections in one share.
                t.link_ok(&t.bald(linker), &["--threads=1", "entry.o", &object]);
                let (symbols, image) = (t.symbols(), Image::read(&t.path("out")));
                for align in order {
                    let address = symbols[&format!("{label}{align}")];
                    let context = format!("{linker} {order:?}: {name}{align} at {address:#x}");
                    assert_eq!(address % align, 0, "{context}");
                    let home = image.sections.iter().find(|s| s.addr <= address && address < s.addr + s.size).unwrap();
                    assert!(home.align >= align, "{context} in {home:?}");
                }
            }
        }
    }
}
