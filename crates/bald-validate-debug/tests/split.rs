#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::Error;
use bald_validate_debug::verify_split;
use std::fs;
use std::os::unix::fs::symlink;
use std::process::Command;

fn section(bytes: &[u8], name: &[u8]) -> std::ops::Range<usize> {
    let obj = bald_validate_elf::parse(bytes).unwrap();
    let s = obj.sections.iter().find(|s| s.name == name).unwrap();
    s.offset as usize..(s.offset + s.size) as usize
}

fn refresh(image: &[u8], debug: &[u8]) -> Vec<u8> {
    let mut copy = image.to_vec();
    let end = section(image, b".gnu_debuglink").end;
    copy[end - 4..end].copy_from_slice(&crc32fast::hash(debug).to_le_bytes());
    copy
}

fn disagreement(result: Result<bald_validate_debug::Coverage, Error>, why: &str) {
    assert!(matches!(&result,Err(Error::Contradiction(message)) if message.contains(why)), "{result:?}");
}

#[test]
fn gnu_debuglink_and_dwarf5_agree_with_the_checked_static_link() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else { return };
    for compiler in ["gcc", "clang"] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        symlink(fs::canonicalize(&linker).unwrap(), dir.join("ld.bfd")).unwrap();
        fs::write(
            dir.join("a.c"),
            r#"
extern int f(int);
__attribute__((noinline)) int pass(int value) {return f(value) - 7;}
void _start(void) {
    long rc=pass(2);
    __asm__ volatile ("syscall"::"a"(60L),"D"(rc):"rcx","r11","memory");
    __builtin_unreachable();
}"#,
        )
        .unwrap();
        fs::write(
            dir.join("b.c"),
            r#"
__attribute__((noinline)) int add(int value) {return value + 5;}
int f(int value) {return add(value);}
"#,
        )
        .unwrap();
        let cc = |args: &[&str]| {
            let result = Command::new(compiler).current_dir(dir).args(args).output().unwrap();
            assert!(result.status.success(), "{compiler} {args:?} {result:?}");
        };
        cc(&[
            "-ffreestanding",
            "-fno-pie",
            "-ffunction-sections",
            "-gdwarf-5",
            "-O1",
            "-fno-stack-protector",
            "-fcf-protection=none",
            "-c",
            "a.c",
            "b.c",
        ]);
        cc(&[
            "-fuse-ld=bfd",
            "-B./",
            "-nostdlib",
            "-static",
            "-Wl,--no-incremental,--build-id=none,--separate-debug-file=app.debug,-e,_start",
            "-o",
            "app",
            "a.o",
            "b.o",
        ]);
        assert!(Command::new(dir.join("app")).status().unwrap().success());
        let [a, b, app, debug] = ["a.o", "b.o", "app", "app.debug"].map(|name| fs::read(dir.join(name)).unwrap());
        let verify =
            |first: &[u8], program: &[u8], data: &[u8]| verify_split(&[first, &b], program, b"app.debug", data);
        let coverage = verify(&a, &app, &debug).unwrap();
        map_and_id(dir, compiler, &[&a, &b]);
        assert_eq!((coverage.units, coverage.functions), (2, 4));
        assert!(coverage.debug_fields > 20);
        disagreement(verify_split(&[&a, &b], &app, b"stale.debug", &debug), "name");
        let mut wrong = app.clone();
        wrong[section(&app, b".gnu_debuglink").start + 10] ^= 1;
        disagreement(verify(&a, &wrong, &debug), "padding");
        wrong = app.clone();
        wrong[section(&app, b".text").start] ^= 1;
        assert!(verify(&a, &wrong, &debug).is_err());
        let mut damaged = debug.clone();
        damaged[section(&debug, b".debug_line").start] ^= 1;
        disagreement(verify(&a, &app, &damaged), "checksum");
        disagreement(verify(&a, &refresh(&app, &damaged), &damaged), "payload");
        // Mutate the translated address itself, then recompute the CRC.
        let mut damaged = debug.clone();
        let obj = bald_validate_elf::parse(&a).unwrap();
        let field = obj
            .relas
            .iter()
            .find(|r| r.kind == 1 && matches!(obj.sections[r.section].name, b".debug_addr" | b".debug_rnglists"))
            .unwrap();
        let output = section(&debug, obj.sections[field.section].name);
        damaged[output.start + field.offset as usize] ^= 1;
        disagreement(verify(&a, &refresh(&app, &damaged), &damaged), "code address");
        let mut damaged = debug.clone();
        let symbol = section(&debug, b".symtab").end - 16;
        damaged[symbol] ^= 1;
        disagreement(verify(&a, &refresh(&app, &damaged), &damaged), "symbol table");
        // Preserve the translated fields but shorten a compilation-unit
        // interval in both files. GCC emits start_length, Clang startx_length.
        let mut short = a.clone();
        let mut damaged = debug.clone();
        let source = section(&a, b".debug_rnglists");
        let target = section(&debug, b".debug_rnglists");
        let length = match &a[source.clone()] {
            [..] if a[source.start + 12] == 7 => 21,
            [..] if a[source.start + 16] == 3 => 18,
            other => panic!("unexpected range list {other:?}"),
        };
        short[source.start + length] -= 1;
        damaged[target.start + length] -= 1;
        disagreement(verify(&short, &refresh(&app, &damaged), &damaged), "compilation-unit range");
        if compiler == "gcc" {
            let mut short = a.clone();
            let mut damaged = debug.clone();
            short[section(&a, b".debug_aranges").start + 24] -= 1;
            damaged[section(&debug, b".debug_aranges").start + 24] -= 1;
            disagreement(verify(&short, &refresh(&app, &damaged), &damaged), "address index");
        }
        // Change both copies of a debug-only name. Relocations, ordinary
        // bytes and checksum all agree. The named range must still match.
        let rename = |data: &[u8]| {
            let mut changed = data.to_vec();
            let strings = section(data, b".debug_str");
            let pos = data[strings.clone()].windows(5).position(|w| w == b"pass\0").unwrap();
            changed[strings.start + pos + 3] = b't';
            changed
        };
        let damaged = rename(&debug);
        disagreement(verify(&rename(&a), &refresh(&app, &damaged), &damaged), "subprogram");
    }
}

fn map_and_id(dir: &std::path::Path, compiler: &str, inputs: &[&[u8]]) {
    use bald_validate_debug::{map::Map, projection::build_id_input, verify_split_with};

    let link = |output: &str, style: &str, extra: &[&str]| {
        let result = Command::new(compiler)
            .current_dir(dir)
            .args(["-fuse-ld=bfd", "-B./", "-nostdlib", "-static", "-Wl,--no-incremental,-e,_start"])
            .arg(format!("-Wl,--build-id={style}"))
            .args(extra)
            .args(["a.o", "b.o", "-o", output])
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
    };
    for style in ["sha1", "sha256"] {
        link("mapped", style, &["-Wl,--separate-debug-file=mapped.debug,-Map=app.map"]);
        link("unsplit", style, &[]);
        let [image, debug, map, joined] =
            ["mapped", "mapped.debug", "app.map", "unsplit"].map(|name| fs::read(dir.join(name)).unwrap());
        // This is a byte-for-byte comparison, including the ELF header,
        // alignment gaps, linked DWARF payloads and section table.
        assert_eq!(build_id_input(&image, &debug).unwrap(), joined);
        let verify = |app: &[u8], companion: &[u8], map: &[u8]| {
            verify_split_with(
                inputs,
                app,
                b"mapped.debug",
                companion,
                style.parse().unwrap(),
                Some(Map { bytes: map, paths: &[b"a.o", b"b.o"] }),
            )
        };
        verify(&image, &debug, &map).unwrap();
        let mut bad = debug.clone();
        let field = section(&debug, b".note.gnu.build-id").start + 16;
        bad[field] ^= 1;
        let mut app = refresh(&image, &bad);
        disagreement(verify(&app, &bad, &map), "mirror");
        // Even a common ID and repaired debuglink fail the digest.
        app[field] ^= 1;
        disagreement(verify(&app, &bad, &map), "build ID");
        for needle in
            [b"0x0000000000401000".as_slice(), b".text.pass", b"pass\n", b"a.o", b".debug_info", b"__bss_start"]
        {
            let mut wrong = map.clone();
            let at = map.windows(needle.len()).rposition(|w| w == needle).unwrap();
            let field = if needle.starts_with(b"0x") { at + needle.len() - 1 } else { at };
            wrong[field] ^= 1;
            disagreement(verify(&image, &debug, &wrong), "map");
        }
        let mut extra = map.clone();
        extra.extend_from_slice(b" 0x401001 pass\n");
        disagreement(verify(&image, &debug, &extra), "extra map");
    }
}
