//! Frozen archive demand must change the target of a preexisting call.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;
use bald_validate::{Error, validate_invocation};
use bald_validate_capture::replay;
use std::fs;
use std::process::Command;

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn pull_strong_member_then_restore_weak_winner() {
    // Keep the same symbol semantics in two real layouts.
    assert_ne!(run(8), run(32));
}

fn run(padding: usize) -> u64 {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("weak.c"),
        r#"
int first(void){return 21;}
extern __typeof__(first) pick __attribute__((weak,alias("first"),visibility("hidden")));
"#,
    )
    .unwrap();
    fs::write(
        dir.join("strong.c"),
        r#"
int extra(void){return 43;}
extern __typeof__(extra) pick __attribute__((alias("extra"),visibility("hidden")));
"#,
    )
    .unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(dir)
            .args(["-c", "-O2", "-fPIC", "weak.c", "strong.c"])
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new("ar").current_dir(dir).args(["crsD", "both.a", "weak.o", "strong.o"]).status().unwrap().success()
    );

    let mut gcc = hosted::compiler(dir, "gcc", "bfd");
    gcc.args([
        "-B",
        "shim/",
        "-O2",
        "-fPIC",
        "-fno-use-linker-plugin",
        "-fuse-ld=bfd",
        "-shared",
        "-Wl,--incremental,--stats,--no-fork,-soname,libdemo.so,--eh-frame-hdr,--build-id=0x1234abcd",
        "caller.o",
        "both.a",
        "-o",
        "libdemo.so",
    ]);
    let client = tempfile::tempdir().unwrap();
    let mut moved = None;
    for (step, pull) in [false, true, false].into_iter().enumerate() {
        let more = if pull { "call extra@PLT\nadd %eax,%ebx\n" } else { "" };
        fs::write(
            dir.join("caller.s"),
            format!(
                r#"
.text
.globl answer
.type answer,@function
.hidden pick
.space {padding},0x90
answer:
push %rbx
call pick
mov %eax,%ebx
{more}mov %ebx,%eax
pop %rbx
ret
.size answer,.-answer
.section .note.GNU-stack,"",@progbits
"#
            ),
        )
        .unwrap();
        assert!(Command::new("gcc").current_dir(dir).args(["-c", "caller.s"]).status().unwrap().success());
        let result = gcc.output().unwrap();
        let log = String::from_utf8_lossy(&result.stderr);
        // Selecting and removing the competitor both require a full relink.
        assert!(result.status.success() && log.contains("startup:"), "{log}");
        if step != 0 {
            assert!(log.contains("replace-declined:"), "{log}");
        }
        let pin = fs::read_to_string(dir.join("pin")).unwrap();
        let saved = replay(&dir.join("frozen"), pin.trim()).unwrap();
        fs::remove_dir_all(dir.join("frozen")).unwrap();
        validate_invocation(&saved.invocation, &saved.image).unwrap();
        assert_eq!(saved.image, fs::read(dir.join("libdemo.so")).unwrap());
        let selected = bald_validate_invocation::select_dynamic(&saved.invocation).unwrap();
        let members: Vec<_> = selected
            .owners
            .iter()
            .filter(|o| o.path.ends_with("both.a"))
            .map(|o| o.member.as_ref().unwrap().1.as_slice())
            .collect();
        assert_eq!(members, if pull { vec![b"weak.o".as_slice(), b"strong.o"] } else { vec![b"weak.o".as_slice()] });
        let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
        let addr = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap().value;
        let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
        let at = addr(b"answer") + 1;
        let offset = (text.offset + at - text.addr) as usize;
        assert_eq!(saved.image[offset], 0xe8);
        let target = |name: &[u8]| i32::try_from(i128::from(addr(name)) - i128::from(at) - 5).unwrap().to_le_bytes();
        assert_eq!(saved.image[offset + 1..offset + 5], target(if pull { b"extra" } else { b"first" }));
        if pull {
            moved = Some(at);
            // The displaced weak body still exists as first. Reject its
            // address both alone and with agreeing output symbol metadata.
            let mut wrong = saved.image.clone();
            wrong[offset + 1..offset + 5].copy_from_slice(&target(b"first"));
            let err = validate_invocation(&saved.invocation, &wrong).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("expected target")), "{err:?}");
            let symtab = elf.sections.iter().find(|s| s.name == b".symtab").unwrap();
            let strtab = elf.sections[symtab.link].data;
            let row = symtab
                .data
                .as_chunks::<24>()
                .0
                .iter()
                .position(|r| {
                    let start = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                    strtab[start..].starts_with(b"pick\0")
                })
                .unwrap();
            let value = symtab.offset as usize + 24 * row + 8;
            assert_eq!(wrong[value..value + 8], addr(b"extra").to_le_bytes());
            wrong[value..value + 8].copy_from_slice(&addr(b"first").to_le_bytes());
            let err = validate_invocation(&saved.invocation, &wrong).unwrap_err();
            assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong output definition")), "{err:?}");
        }
        if step == 0 {
            fs::write(client.path().join("libdemo.so"), &saved.image).unwrap();
            let app = hosted::capture(
                client.path(),
                "gcc",
                "bfd",
                "#include <stdio.h>\nextern int answer(void); int main(void){printf(\"%d\\n\",answer());}",
                &["-fPIE", "-pie", "./libdemo.so"],
            );
            validate_invocation(&app.invocation, &app.image).unwrap();
        }
        let result = Command::new(client.path().join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, if pull { b"86\n" } else { b"21\n" });
    }
    moved.unwrap()
}
