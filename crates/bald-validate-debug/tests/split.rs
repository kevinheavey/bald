#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::Error;
use bald_validate_debug::verify_split;
use std::fs;
use std::os::unix::fs::symlink;
use std::process::Command;

fn section(bytes: &[u8], name: &[u8]) -> std::ops::Range<usize> {
    let obj = bald_validate_elf::parse_companion(bytes).unwrap();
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
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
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
        let build = || {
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
            let options =
                bald_validate::Options { driver: Some(bald_validate_invocation::Driver::Gnu), ..Default::default() };
            let native = bald_validate::validate(&options, &[&a, &b], &app).unwrap();
            let report = verify_split(&[&a, &b], &app, b"app.debug", &debug).unwrap();
            assert_eq!(native.sections, report.runtime.sections);
            assert!(report.line_rows >= 4);
            (a, b, app, debug)
        };
        let (a, b, app, debug) = build();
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
        // Grow an earlier function, moving f, and change its source line.
        let address = |app: &[u8], data: &[u8], line: usize| {
            let elf = bald_validate_elf::parse(app).unwrap();
            let addr = elf.symbols.iter().find(|s| s.name == b"f").unwrap().value;
            fs::write(dir.join("lines.debug"), data).unwrap();
            let resolved = Command::new("addr2line")
                .current_dir(dir)
                .args(["-e", "lines.debug", &format!("{addr:x}")])
                .output()
                .unwrap();
            assert!(
                resolved.status.success()
                    && String::from_utf8_lossy(&resolved.stdout).trim_end().ends_with(&format!("b.c:{line}")),
                "{resolved:?}"
            );
            addr
        };
        let old = address(&app, &debug, 3);
        let entry = dir.join("a.c");
        let source = fs::read_to_string(&entry).unwrap();
        let extra = "value=copy;".repeat(20);
        fs::write(entry, source.replace("return f(value)", &format!("volatile int copy=value;{extra}return f(value)")))
            .unwrap();
        let other = dir.join("b.c");
        fs::write(&other, format!("\n\n{}", fs::read_to_string(&other).unwrap())).unwrap();
        let (a, b, moved, mut companion) = build();
        let current = address(&moved, &companion, 5);
        assert_ne!(old, current);
        let inputs = [a.as_slice(), b.as_slice()];
        disagreement(verify_split(&inputs, &moved, b"app.debug", &debug), "checksum");
        assert!(matches!(
            verify_split(&inputs, &refresh(&moved, &debug), b"app.debug", &debug),
            Err(Error::Contradiction(_))
        ));
        // Substitute only the old line address, retaining the new line
        // program, symbol table and a matching debuglink checksum.
        let line = section(&companion, b".debug_line");
        let start =
            companion[line.clone()].windows(8).position(|bytes| bytes == current.to_le_bytes()).unwrap() + line.start;
        companion[start..start + 8].copy_from_slice(&old.to_le_bytes());
        disagreement(
            verify_split(&inputs, &refresh(&moved, &companion), b"app.debug", &companion),
            "wrong code address",
        );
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

fn compile_unit(dir: &std::path::Path, source: &str, target: &str, split: bool) {
    let run = |cmd: &mut Command| {
        let output = cmd.current_dir(dir).output().unwrap();
        assert!(output.status.success(), "{cmd:?} {output:?}");
    };
    if source.ends_with(".rs") {
        let mut compiler = Command::new("rustc");
        if split {
            compiler.args(["-Csplit-debuginfo=unpacked", "-Csave-temps"]);
        }
        run(compiler.args([
            "--crate-type=lib",
            "--emit=obj",
            "--edition=2024",
            "-O",
            "-g",
            "-Cpanic=abort",
            "-Cdwarf-version=5",
            "-Crelocation-model=static",
            source,
            "-o",
            target,
        ]));
    } else {
        let mut compiler = Command::new("clang++");
        if split {
            compiler.arg("-gsplit-dwarf");
        }
        run(compiler.args([
            "-O2",
            "-ffreestanding",
            "-fno-pie",
            "-ffunction-sections",
            "-fno-exceptions",
            "-gdwarf-5",
            "-c",
            source,
            "-o",
            target,
        ]));
    }
}

fn gc_link(dir: &std::path::Path, inputs: &[&str], sha1: bool) {
    let output = Command::new("./ld.bfd")
        .args([
            "--no-fork",
            "--no-incremental",
            "-static",
            "--gc-sections",
            "-e",
            "_start",
            if sha1 { "--build-id=sha1" } else { "--build-id=none" },
            "--compress-debug-sections=zlib",
            "--separate-debug-file=app.debug",
            "-o",
            "app",
        ])
        .args(inputs)
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn optimized_units_with_inline_ranges_gc_and_compressed_debug() {
    use bald_validate_debug::{Request, verify};
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    for (rust, split) in [(false, false), (false, true), (true, false), (true, true)] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        symlink(fs::canonicalize(&linker).unwrap(), dir.join("ld.bfd")).unwrap();
        if rust {
            fs::write(
                dir.join("inline.rs"),
                r#"
#![no_std]
#[inline(always)] fn twice(x:i32) -> i32 { core::hint::black_box(x.wrapping_mul(2)) }
#[unsafe(no_mangle)] pub extern "C" fn extra(x:i32)->i32 { twice(x).wrapping_add(9) }
#[unsafe(no_mangle)] pub extern "C" fn unused(x:i32)->i32 { twice(x).wrapping_add(7) }
#[unsafe(no_mangle)] pub extern "C" fn _start(x:i32)->i32 { twice(x).wrapping_sub(1) }
"#,
            )
            .unwrap();
        } else {
            fs::write(
                dir.join("inline.cc"),
                r#"
inline int twice(int x){ volatile int y = x; return y * 2; }
int extra(int x) { return twice(x) + 9; }
int unused(int x) { return twice(x) + 7; }
extern "C" int _start(int x) { return twice(x) - 1; }
"#,
            )
            .unwrap();
        }
        compile_unit(dir, if rust { "inline.rs" } else { "inline.cc" }, "unit.o", split);
        gc_link(dir, &["unit.o"], rust && split);
        let [input, program, debug] = ["unit.o", "app", "app.debug"].map(|name| fs::read(dir.join(name)).unwrap());
        let path =
            fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).find(|p| p.extension().is_some_and(|s| s == "dwo"));
        assert_eq!(path.is_some(), split);
        let dwo = path.as_ref().map(|p| fs::read(p).unwrap());
        let check = |data: &[u8], child: Option<&[u8]>| {
            let mut req = Request { gc_sections: true, ..Default::default() };
            if rust && split {
                req.build_id = "sha1".parse().unwrap();
            }
            if let Some(file) = child {
                req.dwo.insert(path.as_ref().unwrap().file_name().unwrap().as_encoded_bytes(), file);
            }
            verify(&[&input], &refresh(&program, data), b"app.debug", data, req)
        };
        assert_eq!(program, refresh(&program, &debug));
        let report = check(&debug, dwo.as_deref()).unwrap();
        assert_eq!((report.runtime.sections, report.functions, report.discarded_functions), (1, 1, 2));
        assert!(report.inline_ranges > 0);
        if let Some(mut wrong) = dwo {
            if !rust {
                // Even a reference to another real function is wrong for
                // a collected function. Restore the checksum independently.
                let mut stale = debug.clone();
                let table = section(&debug, b".debug_addr");
                let at = table.start + 8;
                assert_eq!(stale[at..at + 8], [0; 8]);
                let pc = bald_validate_elf::parse(&program).unwrap().entry;
                stale[at..at + 8].copy_from_slice(&pc.to_le_bytes());
                disagreement(check(&stale, Some(&wrong)), "wrong code address");
            }
            // Same filenames and valid encodings, different unit identity.
            let at = section(&wrong, b".debug_info.dwo").start + 12;
            wrong[at] ^= 1;
            disagreement(check(&debug, Some(&wrong)), "wrong split compilation unit");
        } else {
            assert!(report.compressed_sections > 0);
            let elf = bald_validate_elf::parse_companion(&debug).unwrap();
            let s = elf.sections.iter().find(|s| s.flags & 0x800 != 0).unwrap();
            let mut damaged = debug.clone();
            damaged[(s.offset + s.size) as usize - 1] ^= 1;
            disagreement(check(&damaged, None), "zlib stream");
            let mut damaged = debug.clone();
            let size = s.offset as usize + 8;
            damaged[size..size + 8].copy_from_slice(&u64::MAX.to_le_bytes());
            disagreement(check(&damaged, None), "exceeds input size");
        }
    }
}

#[test]
fn mixed_cpp_and_rust_skeletons_require_their_own_split_units() {
    use bald_validate_debug::{Request, verify};
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    symlink(fs::canonicalize(&linker).unwrap(), dir.join("ld.bfd")).unwrap();
    fs::write(
        dir.join("main.cc"),
        r#"
inline int twice(int x) { volatile int y = x; return y * 2; }
int unused(int x) { return twice(x) + 7; }
extern "C" int adjust(int);
extern "C" int _start(int x) { return adjust(twice(x)) - 1; }
"#,
    )
    .unwrap();
    fs::write(
        dir.join("math.rs"),
        r#"
#![no_std]
#[inline(always)] fn twice(x:i32) -> i32 { core::hint::black_box(x.wrapping_mul(2)) }
#[unsafe(no_mangle)] pub extern "C" fn adjust(x:i32) -> i32 { twice(x).wrapping_add(9) }
#[unsafe(no_mangle)] pub extern "C" fn discarded(x:i32) -> i32 { twice(x).wrapping_add(7) }
"#,
    )
    .unwrap();
    compile_unit(dir, "main.cc", "main.o", true);
    compile_unit(dir, "math.rs", "math.o", true);
    gc_link(dir, &["main.o", "math.o"], true);
    let [cpp, rust, app, debug, main_dwo] =
        ["main.o", "math.o", "app", "app.debug", "main.dwo"].map(|name| fs::read(dir.join(name)).unwrap());
    let path = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.extension().is_some_and(|s| s == "dwo") && !p.ends_with("main.dwo"))
        .unwrap();
    let math_dwo = fs::read(&path).unwrap();
    let check = |first: &[u8], second: Option<&[u8]>| {
        let mut request = Request { gc_sections: true, build_id: "sha1".parse().unwrap(), ..Default::default() };
        request.dwo.insert(b"main.dwo", first);
        if let Some(data) = second {
            request.dwo.insert(path.file_name().unwrap().as_encoded_bytes(), data);
        }
        verify(&[&cpp, &rust], &app, b"app.debug", &debug, request)
    };
    use bald_validate_debug::{CompilerPins, PinnedError};
    let mut request = Request { gc_sections: true, build_id: "sha1".parse().unwrap(), ..Default::default() };
    let rust_name = path.file_name().unwrap().as_encoded_bytes();
    request.dwo.insert(b"main.dwo", &main_dwo);
    request.dwo.insert(rust_name, &math_dwo);
    let pins = CompilerPins::record(&[&cpp, &rust], &request);
    let run = |req| pins.verify(&[&cpp, &rust], &app, b"app.debug", &debug, req);
    run(request.clone()).unwrap();
    assert!(matches!(
        pins.verify(&[&rust, &cpp], &app, b"app.debug", &debug, request.clone()),
        Err(PinnedError::Evidence("changed compiler object"))
    ));
    request.dwo.remove(rust_name);
    assert!(matches!(run(request.clone()), Err(PinnedError::Evidence("missing compiler DWO"))));
    // Change one byte outside the split unit header. Matching names and
    // DWARF IDs alone would not bind this part of the sidecar.
    let mut stale = math_dwo.clone();
    *stale.last_mut().unwrap() ^= 1;
    request.dwo.insert(rust_name, &stale);
    assert!(matches!(run(request), Err(PinnedError::Evidence("changed compiler DWO"))));
    let report = check(&main_dwo, Some(&math_dwo)).unwrap();
    assert_eq!((report.runtime.sections, report.runtime.fields), (2, 1));
    assert_eq!((report.units, report.functions, report.discarded_functions), (2, 2, 2));
    assert!(report.compressed_sections > 0 && report.inline_ranges >= 2);
    assert!(matches!(check(&main_dwo, None), Err(Error::Unsupported(s)) if s.contains("missing compiler DWO")));
    disagreement(check(&math_dwo, Some(&main_dwo)), "wrong split compilation unit");
}

#[test]
fn local_functions_share_one_line_sequence_but_keep_distinct_named_ranges() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    symlink(fs::canonicalize(linker).unwrap(), dir.join("ld.bfd")).unwrap();
    fs::write(
        dir.join("multi.c"),
        r#"
static inline int twice(int x){ volatile int y = x; return y * 2; }
__attribute__((noinline)) static int first(int x) {return twice(x)+5;}
__attribute__((noinline)) static int second(int x) {return twice(x)-3;}
int _start(int x) {return first(x)+second(x);}
"#,
    )
    .unwrap();
    for args in [
        &["-ffreestanding", "-fno-pie", "-gdwarf-5", "-O1", "-c", "multi.c"][..],
        &[
            "-fuse-ld=bfd",
            "-B./",
            "-nostdlib",
            "-static",
            "-Wl,--no-incremental,--build-id=none,--separate-debug-file=app.debug,-e,_start",
            "-o",
            "app",
            "multi.o",
        ],
    ] {
        let out = Command::new("clang").current_dir(dir).args(args).output().unwrap();
        assert!(out.status.success(), "{out:?}");
    }
    let [input, app, mut debug] = ["multi.o", "app", "app.debug"].map(|n| fs::read(dir.join(n)).unwrap());
    let run = |data: &[u8]| verify_split(&[&input], &refresh(&app, data), b"app.debug", data);
    let report = run(&debug).unwrap();
    assert_eq!(report.functions, 3);
    assert!(report.inline_ranges > 0);
    let addr = section(&debug, b".debug_addr");
    let records = &mut debug[addr];
    let program = bald_validate_elf::parse(&app).unwrap();
    let at = |name: &[u8]| {
        let pc = program.symbols.iter().find(|s| s.name == name).unwrap().value.to_le_bytes();
        records.windows(8).position(|b| b == pc).unwrap()
    };
    let (first, second) = (at(b"first"), at(b"second"));
    records.copy_within(first..first + 8, second);
    disagreement(run(&debug), "wrong code address");
}

#[test]
fn separated_pie_and_library_preserve_loaded_code_through_strip() {
    use bald_validate_debug::verify_dynamic;
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    for (symbol, args) in [("_start", "-pie -e _start"), ("exported", "-shared -soname libtest.so")] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        symlink(fs::canonicalize(&linker).unwrap(), dir.join("ld.bfd")).unwrap();
        let run = |tool: &str, args: &[&str]| {
            let out = Command::new(tool).current_dir(dir).args(args).output().unwrap();
            assert!(out.status.success(), "{out:?}");
        };
        let spellings =
            format!("ld.bfd --no-incremental --no-fork --hash-style=both --build-id=none {args} -o app main.o");
        let build = |id| {
            let line = if id == 7 { "\n" } else { "" };
            fs::write(dir.join("main.c"), format!("{line}int {symbol}(int x) {{return x + {id};}}")).unwrap();
            run("clang", &["-ffreestanding", "-fPIC", "-gdwarf-5", "-O1", "-c", "main.c"]);
            let mut flags = spellings.split_whitespace().skip(1).collect::<Vec<_>>();
            flags.push("--separate-debug-file=app.debug");
            run("./ld.bfd", &flags);
            run("objcopy", &["--strip-all", "app", "stripped"]);
            ["app", "stripped", "app.debug"].map(|n| fs::read(dir.join(n)).unwrap())
        };
        let [_, old, old_debug] = build(7);
        let [app, stripped, mut debug] = build(8);
        let cmd =
            bald_validate_invocation::capture(dir, &spellings.split_whitespace().map(Into::into).collect::<Vec<_>>())
                .unwrap();
        let verify = |data: &[u8], package: &[u8]| verify_dynamic(&cmd, &app, b"app.debug", data, Some(package));
        verify_dynamic(&cmd, &app, b"app.debug", &debug, None).unwrap();
        verify(&debug, &stripped).unwrap();
        assert!(verify(&debug, &old).is_err());
        let image = bald_validate_elf::parse_pie(&debug).unwrap();
        let off = image.sections.iter().find(|s| s.name == b".debug_info").unwrap().offset as usize;
        debug[off] ^= 1;
        let refresh = |bytes: &[u8], data: &[u8]| {
            let mut bytes = bytes.to_vec();
            let image = bald_validate_elf::parse_pie(&bytes).unwrap();
            let section = image.sections.iter().find(|s| s.name == b".gnu_debuglink").unwrap();
            let end = (section.offset + section.size) as usize;
            bytes[end - 4..end].copy_from_slice(&crc32fast::hash(data).to_le_bytes());
            bytes
        };
        for companion in [&debug, &old_debug] {
            let app = refresh(&app, companion);
            let stripped = refresh(&stripped, companion);
            disagreement(verify_dynamic(&cmd, &app, b"app.debug", companion, Some(&stripped)), "DWARF payload");
        }
    }
}
