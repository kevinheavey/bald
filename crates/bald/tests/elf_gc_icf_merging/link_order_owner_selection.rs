//! `SHF_LINK_ORDER` metadata kept with its live owner through
//! `--gc-sections`, partial links and edits, by GNU ld 2.44, LLD and both
//! bald personalities.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::gnu_ld;
use bald_test_support_host_tools::skip_unless;

#[test]
fn link_order_metadata_follows_the_live_owner_across_gc_partial_links_and_edits() {
    skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    skip_unless!(gnu_ld().is_file(), "skipping: GNU ld 2.44 is not available");
    let t = AsmLinks::new();
    let names = ["a", "b", "dead"];
    let owners: String = names
        .iter()
        .map(|n| {
            format!(
                ".section .text.{n},\"ax\",@progbits\n.globl {n}\n{n}:mov $42,%eax\nret\n.section .meta.{n},\"ao\",@progbits,.text.{n}\n.quad {n}\n"
            )
        })
        .collect();
    let owners = t.obj("owners", &owners);
    for selected in ["a", "b", "a"] {
        let start = t.obj(
            "start",
            &format!(".text\n.globl _start\n_start:call {selected}\nmov %eax,%edi\nmov $60,%eax\nsyscall\n"),
        );
        for (n, linker) in t.gnu_lld_and_bald().iter().enumerate() {
            t.link_to_ok(linker, "partial", &["-r", &owners], false);
            let output = format!("owners{n}");
            for inputs in [[start.as_str(), &owners], [start.as_str(), "partial"]] {
                t.checked(linker, &output, &["--gc-sections", inputs[0], inputs[1]]);
                let image = Image::read(&t.path(&output));
                let case = format!("{} {inputs:?} {selected}", linker.display());
                for name in names {
                    assert_eq!(image.has(&format!(".meta.{name}")), name == selected, "{case}");
                }
                let meta = image.expect(&format!(".meta.{selected}"));
                let owner = &image.sections[meta.link as usize];
                let pointer = u64::from_le_bytes(image.contents(meta).try_into().unwrap());
                assert_eq!(pointer, image.symbol(selected), "{case}");
                assert!((owner.addr..owner.addr + owner.size).contains(&pointer), "{case}");
                assert_eq!(t.exit_code(&output), Some(42), "{case}");
            }
        }
    }
}

#[test]
fn live_link_order_record_cannot_lose_its_owner() {
    skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    skip_unless!(gnu_ld().is_file(), "skipping: GNU ld 2.44 is not available");
    let t = AsmLinks::new();
    let records = t.obj(
        "records",
        r#"
        .section .text.aux,"ax",@progbits
        .globl owner
        owner: ret
        .section rows,"ao",@progbits,owner
        .globl field
        field: .long 42
    "#,
    );
    let start = t.obj("consumer", ".globl _start\n_start: mov field(%rip),%edi\nmov $60,%eax\nsyscall\n");
    let idle = t.obj("idle", ".globl _start\n_start: mov $42,%edi\nmov $60,%eax\nsyscall\n");
    for (index, linker) in t.gnu_lld_and_bald().iter().enumerate() {
        t.link_fails(linker, &["--gc-sections", &start, &records], "discarded section");
        t.link_fails(linker, &["--gc-sections", "-u", "field", &start, &records], "discarded section");
        let output = format!("ordered{index}");
        t.checked(linker, &output, &["--gc-sections", "-u", "owner", &start, &records]);
        assert_eq!(t.exit_code(&output), Some(42));
        t.checked(linker, &output, &["--gc-sections", &idle, &records]);
        assert!(!Image::read(&t.path(&output)).has("rows"));
    }
    // Without a live use, GNU ld lets the record follow its owner.
    let args = ["--gc-sections", "-u", "field", &idle, &records];
    let [gnu, lld] = t.pairs();
    for linker in gnu {
        t.checked(&linker, "forced", &args);
        assert!(!Image::read(&t.path("forced")).has("rows"));
    }
    for linker in lld {
        t.link_fails(&linker, &args, "discarded section");
    }
}

/// A section goes with a copy of a group that loses, if it follows a member
/// (`SHF_LINK_ORDER`) or another follower, also if that one comes later in
/// the file. Nobody misses a name that only such a section uses. LLD refuses
/// such a link.
#[test]
fn followers_of_a_lost_member_go_in_any_order() {
    // Clang wants the symbol of an owner before its follower.
    let Some(t) = AsmLinks::ready(&["as"], true) else { return };
    let member = ".section .text.g,\"axG\",@progbits,group,comdat\n.globl g\ng: .Lg: ret\n";
    let first =
        t.obj("first", &format!(".globl _start\n_start: call g\nmov $60,%eax\nxor %edi,%edi\nsyscall\n{member}"));
    t.write(
        "second.s",
        &format!(
            ".section .follows.last,\"ao\",@progbits,.Lnext\n.quad missing\n.section .follows.next,\"ao\",@progbits,.Lg\n.Lnext: .quad 2\n{member}"
        ),
    );
    t.tool("as", &["second.s", "-o", "second.o"]);
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.checked(&linker, "out", &[&first, "second.o"]);
        let image = Image::read(&t.path("out"));
        for name in [".follows.last", ".follows.next"] {
            assert!(!image.has(name), "{} kept {name}", linker.display());
        }
    }
}
