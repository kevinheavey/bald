#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! The proof about `_end`, `_edata`, `__bss_start` and `etext` (verification/aeneas/EdgeStage.lean) assumes some
//! facts about the order of the sections. Ordinary links of every kind have to meet them, or the proof says
//! nothing about these.

use bald_test_support_host_tools::elf_image::{Image, SHF_ALLOC, SHF_TLS, SHT_NOBITS, Section};
use bald_test_support_host_tools::{gcc_links::GccLinks, have};

const PAGE: u64 = 4096;
const WRITE: u64 = 1;
const CODE: u64 = 4;
const LARGE: u64 = 1 << 28;
const PT_LOAD: u32 = 1;
const PT_GNU_RELRO: u32 = 0x6474_e552;

fn end(s: &Section) -> u64 {
    s.addr + s.size
}

/// The conditions that a link does not meet, by their names in the proof.
fn unmet(elf: &Image) -> Vec<String> {
    let mut failed = Vec::new();
    let mut check = |condition: &str, met: bool| {
        if !met {
            failed.push(condition.to_owned());
        }
    };
    let zero = |s: &Section| s.kind == SHT_NOBITS;
    let overlay = |s: &Section| zero(s) && s.flags & SHF_TLS != 0;
    let image: Vec<&Section> =
        elf.sections.iter().filter(|s| s.flags & SHF_ALLOC != 0 && !overlay(s) && s.size != 0).collect();
    let last = *image.last().unwrap();
    let relro = elf.segments.iter().find(|h| h.kind == PT_GNU_RELRO).map_or(0..0, |h| h.vaddr..h.vaddr + h.memsz);

    check("Laid.apart", image.windows(2).all(|pair| end(pair[0]) <= pair[1].addr));
    let bss = |s: &Section| s.name == ".bss";
    check("Usual.bss", image.iter().skip_while(|s| !bss(s)).skip(1).all(|s| zero(s)));
    check("Usual.small", image.iter().all(|s| s.flags & LARGE == 0));
    let first_code = image.iter().position(|s| s.flags & CODE != 0).unwrap();
    let last_code = image.iter().rposition(|s| s.flags & CODE != 0).unwrap();
    check("Usual.code", image[first_code..=last_code].iter().all(|s| s.flags & CODE != 0));
    let loads = || elf.segments.iter().filter(|h| h.kind == PT_LOAD);
    check("Laid.carried", image.iter().all(|s| loads().any(|h| h.vaddr <= s.addr && end(s) <= h.vaddr + h.memsz)));

    // `Split`: where the names come from.
    let names = elf.symbols();
    let is = |name: &str, met: &dyn Fn(u64) -> bool| names.get(name).is_none_or(|&value| met(value));
    let top = end(last);
    check("Split.code", is("etext", &|v| v == end(image[last_code])));
    if image.iter().any(|s| s.flags & WRITE != 0) {
        let cuts = |v: u64| {
            image
                .iter()
                .filter(|s| s.flags & WRITE != 0)
                .all(|s| if zero(s) { !bss(s) || v <= s.addr } else { bss(s) || end(s) <= v })
        };
        check("Split.data", is("_edata", &cuts));
        check("Split.bss", is("__bss_start", &cuts));
        let reach = top.max(relro.end).next_multiple_of(PAGE);
        check("Split.last", is("_end", &|v| top <= v && v <= reach));
        check("Split.top", loads().any(|h| relro.end <= h.vaddr + h.memsz));
    } else {
        let near = |v: u64| top <= v && v <= top.next_multiple_of(PAGE) + PAGE;
        check("Split.none", ["_edata", "__bss_start", "_end"].iter().all(|name| is(name, &near)));
    }
    failed
}

const PROGRAM: &str = r#"
#include <stdio.h>
extern char _end[], _edata[], __bss_start[], etext[];
static __thread int zero;
__thread int initial = 3;
int zeros[100];
int number = 5;
const char *const names[] = {"a", "b"};
__attribute__((constructor)) static void early(void) { zeros[7] = 1; }
int use(int count) {
    zero += count;
    printf("%d %s %d\n", initial + zero + number, names[count & 1], zeros[7]);
    return _end < _edata || __bss_start < _edata || _edata < etext;
}
"#;
const MAIN: &str = "int use(int); int main(int count, char **words) { return use(count); }";
const START: &str = ".globl _start\n_start: mov $60, %eax\nxor %edi, %edi\nsyscall\n.quad _end, _edata, __bss_start\n";

#[test]
fn ordinary_links_meet_what_the_proof_of_their_edges_assumes() {
    if !have(&["gcc"]) {
        return;
    }
    let t = GccLinks::new();
    let bald = t.linker_dir("bfd", "ld.bfd", None);
    let code = t.obj("code", PROGRAM, &["-fPIC"]);
    let main = t.obj("main", MAIN, &["-fPIC"]);
    let link = |arguments: &[&str]| {
        t.link(&bald, "bfd", arguments, "out");
        unmet(&Image::read(&t.path("out")))
    };
    for kind in
        [&["-static"][..], &["-static", "-Wl,-z,norelro"], &["-static-pie"], &["-no-pie"], &["-pie", "-Wl,-z,now"]]
    {
        assert_eq!(link(&[kind, &[&code, &main]].concat()), [""; 0], "{kind:?}");
        assert_eq!(t.run(t.path("out"), &[]), b"9 b 1\n", "{kind:?}");
    }
    assert_eq!(link(&["-shared", &code]), [""; 0]);

    // Without data the names lie behind the last contents, up to a page past the next page boundary.
    let bare = |name: &str, rest: &str| {
        t.write(&format!("{name}.s"), &format!("{START}{rest}"));
        link(&["-static", "-nostdlib", &format!("{name}.s")])
    };
    assert_eq!(bare("aligned", ".section .rodata,\"a\"\n.quad 1\n"), [""; 0]);
    assert_eq!(bare("unaligned", ".section .rodata,\"a\"\n.byte 1\n"), [""; 0]);
    assert_eq!(bare("threads", ".section .tbss,\"awT\",@nobits\n.zero 8\n"), [""; 0]);
    // Zero-filled sections can have other names than `.bss`.
    assert_eq!(bare("other", ".data\n.byte 1\n.section zeros,\"aw\",@nobits\n.balign 16\n.zero 8\n"), [""; 0]);
    // An empty `.bss` can extend the segment.
    assert_eq!(bare("empty", ".data\n.quad 1\n.bss\n.balign 64\n"), [""; 0]);
    // RELRO protects all data that the file stores.
    let array = ".section .init_array,\"aw\"\n.quad 0\n";
    assert_eq!(bare("guarded", array), [""; 0]);
    assert_eq!(bare("cleared", &format!("{array}.bss\n.zero 8\n")), [""; 0]);
    // The file stores `.bss`, and RELRO has data that it does not store.
    assert_eq!(
        bare("stored", ".data\n.quad 1\n.section .bss.x,\"aw\",@progbits\n.quad 1\n.section foo,\"aw\"\n.quad 1\n"),
        [""; 0]
    );
    let empty = ".section .bss.rel.ro,\"aw\",@nobits\n.zero 8\n.section .data.rel.ro.x,\"aw\",@nobits\n.zero 8\n";
    for (name, rest) in [("relro", ""), ("relro_data", ".data\n.quad 1\n"), ("relro_bss", ".bss\n.zero 8\n")] {
        assert_eq!(bare(name, &format!("{empty}{rest}")), [""; 0], "{name}");
        assert_eq!(bare(name, &format!("{array}{empty}{rest}")), [""; 0], "{name} with an array");
    }
    // A segment ends later than its contents before an aligned section without any.
    for (name, section) in [("late", ".section .late,\"aw\",@nobits"), ("code", ".section .routines,\"ax\"")] {
        assert_eq!(bare(name, &format!(".data\n.quad 1\n{section}\n.balign 0x10000\n")), [""; 0], "{name}");
    }
}
