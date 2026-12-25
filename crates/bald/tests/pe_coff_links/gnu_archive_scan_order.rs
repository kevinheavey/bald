//! GNU PE archive scan order and script input provenance.
use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::{P, bald, pe_section, reference_mingw_ld, run, tools};
use std::process::Command;

#[test]
fn archive_provider_follows_reference_and_groups_rescan() {
    bald_test_support_host_tools::skip_unless!(tools());
    for (target, emulation) in [("x86_64-windows-gnu", "i386pep"), ("i686-windows-gnu", "i386pe")] {
        let t = P::new();
        let main = t.assemble("main", target, ".text\n.globl entry\nentry: jmp answer\n");
        let a = t.assemble("a", target, ".text\n.globl answer\nanswer: ret\n.data\n.long 101\n");
        let b = t.assemble("b", target, ".text\n.globl answer\nanswer: ret\n.data\n.long 201\n");
        t.llvm_ar("liba.a", &[&a]);
        t.llvm_ar("libb.a", &[&b]);
        for (group, expected) in [(0, 201u32), (1, 101u32), (2, 101u32)] {
            let exe = t.path("out.exe");
            let mut command = bald("entry", &exe);
            command.args(["-m", emulation]);
            if group == 1 {
                command.arg("--start-group");
            }
            if group == 2 {
                let script = write_fixture(
                    t.path("group.ld"),
                    format!("GROUP ( {} {} )", t.path("liba.a").display(), main.display()),
                );
                command.arg(script);
            } else {
                command.arg(t.path("liba.a")).arg(&main);
            }
            if group == 1 {
                command.arg("--end-group");
            }
            command.arg(t.path("libb.a"));
            run(&mut command);
            assert_eq!(&pe_section(&exe, b".data").1[..4], &expected.to_le_bytes());
        }
    }
}

#[test]
fn whole_archive_members_match_script_file_patterns() {
    let Some(t) = P::with_tools() else { return };
    let main = t.assemble("entry", "x86_64-windows-gnu", ".text\n.globl entry\nentry: ret\n");
    let member = t.assemble("member", "x86_64-windows-gnu", ".section .ta,\"dr\"\n.long 42\n");
    t.llvm_ar("libmembers.a", &[&member]);
    let script =
        write_fixture(t.path("order.ld"), "SECTIONS { .picked : { *libmembers.a:*(.ta) } } INSERT AFTER .text;\n");
    let exe = t.path("out.exe");
    run(bald("entry", &exe)
        .arg(&main)
        .arg("--whole-archive")
        .arg(t.path("libmembers.a"))
        .arg("--no-whole-archive")
        .arg("-T")
        .arg(script));
    assert_eq!(&pe_section(&exe, b".picked").1[..4], &42u32.to_le_bytes());
}

/// GNU ld and ld.lld load the static member for the earlier reference, then
/// report that the whole import library defines the name again.
#[test]
fn a_member_found_before_a_whole_import_library_clashes_with_it() {
    let Some(t) = P::with_llvm("llvm-dlltool") else { return };
    let target = "x86_64-windows-gnu";
    let main = t.assemble("main", target, ".text\n.globl entry\nentry: call answer\nret\n");
    let member = t.assemble("member", target, ".text\n.globl answer\nanswer: ret\n");
    t.llvm_ar("libanswer.a", &[&member]);
    let def = write_fixture(t.path("answer.def"), "LIBRARY answer.dll\nEXPORTS\nanswer\n");
    run(Command::new("llvm-dlltool").args(["-m", "i386:x86-64", "-l"]).arg(t.path("import.a")).arg("-d").arg(def));
    let whole = ["--whole-archive".into(), t.path("import.a"), "--no-whole-archive".into()];
    let (main, member) = ([main], [t.path("libanswer.a")]);
    for (order, links) in [
        ([&main[..], &member, &whole], false),
        ([&member, &main, &whole], true),
        ([&main, &whole, &member], true),
        ([&whole, &main, &member], true),
        ([&member, &whole, &main], true),
    ] {
        let exe = t.path("out.exe");
        let reference = reference_mingw_ld().map(|ld| {
            let mut command = Command::new(ld);
            command.args(["-e", "entry", "-o"]).arg(&exe);
            command
        });
        for mut command in [bald("entry", &exe)].into_iter().chain(reference) {
            let output = command.args(order.concat()).output().unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.success(), links, "{command:?}: {stderr}");
            assert!(links || stderr.contains("answer"), "{command:?}: {stderr}");
        }
    }
}
