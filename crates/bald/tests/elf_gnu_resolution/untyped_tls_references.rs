//! An untyped undefined reference (`extern int errno;`, which GCC writes as
//! STT_NOTYPE) to a TLS definition. LLD 23 compares only typed symbols with
//! the definition ("TLS attribute mismatch" for an STT_OBJECT or STT_FUNC
//! one), links the untyped one and resolves it to the variable's offset in
//! the TLS segment; GNU ld 2.44 refuses any reference whose type differs
//! ("TLS definition in ... mismatches non-TLS reference"). ncurses'
//! configure links a static `errno = 2` probe against libc.a's TLS errno
//! and keys a result on the exit status.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use std::path::Path;

const TLS: &str =
    ".section .tbss,\"awT\",@nobits\n.globl x\n.type x,@object\n.p2align 3\n.zero 8\nx: .zero 4\n.size x,4\n";

/// `f` stores through x with a PC32, a PLT32 and an absolute 32S field, and
/// `d` holds an absolute word, all naming x with `prelude`'s type.
fn references(prelude: &str) -> String {
    format!("{prelude}.text\n.globl f\nf: movl $2, x(%rip)\ncall x\nmovl $3, x\nret\n.data\n.globl d\nd: .quad x\n")
}

/// The address each field of `f` and `d` resolves x to.
fn resolved(path: &Path) -> [u64; 4] {
    let image = Image::read(path);
    let f = image.symbol("f");
    let code = image.bytes_at(f, 22);
    let field = |at: usize| i64::from(i32::from_le_bytes(code[at..at + 4].try_into().unwrap()));
    let pc = |at: usize, next: u64| next.wrapping_add_signed(field(at));
    let word = image.bytes_at(image.symbol("d"), 8);
    [pc(2, f + 10), pc(11, f + 15), field(18) as u64, u64::from_le_bytes(word.try_into().unwrap())]
}

#[test]
fn untyped_reference_to_tls_definition_follows_each_personality() {
    let Some(t) = AsmLinks::ready(&["clang", "ar"], true) else { return };
    t.obj("tls", TLS);
    t.obj("untyped", &references(""));
    let archive = t.archive("libtls", &["tls.o"]);
    let [[gnu, gnu_bald], [lld, lld_bald]] = t.pairs();
    for inputs in [["untyped.o", "tls.o"], ["tls.o", "untyped.o"], ["untyped.o", archive.as_str()]] {
        let args = ["-static", "entry.o", inputs[0], inputs[1]];
        // LLD takes a TLS symbol's value as its offset in the TLS segment.
        assert!(t.frontend_pair(&lld_bald, &lld, &args, resolved), "{inputs:?}");
        assert_eq!(resolved(&t.path("ref")), [8; 4], "{inputs:?}");
        assert!(!t.frontend_pair(&gnu_bald, &gnu, &args, resolved), "{inputs:?}");
        let stderr = String::from_utf8_lossy(&t.link(&gnu_bald, &args).stderr).into_owned();
        let wording = ["x: TLS definition in ", "tls.o", "mismatches non-TLS reference in ", "untyped.o"];
        assert!(wording.iter().all(|part| stderr.contains(part)), "{stderr}");
    }
    // A typed non-TLS reference is refused by both references.
    for kind in ["@object", "@function"] {
        t.obj("typed", &references(&format!(".type x,{kind}\n")));
        for [reference, bald] in t.pairs() {
            for inputs in [["typed.o", "tls.o"], ["tls.o", "typed.o"]] {
                let args = ["-static", "entry.o", inputs[0], inputs[1]];
                assert!(!t.frontend_pair(&bald, &reference, &args, resolved), "{kind} {inputs:?}");
            }
        }
    }
}
