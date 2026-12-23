#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

// The freestanding harness executes the non-throwing path. The validator
// must establish the same exception edges even when that path is all the
// runtime test exercises.
use bald_validate::{Error, validate_invocation};
use bald_validate_elf::parse;
use bald_validate_invocation::capture;
use std::ffi::OsString;
use std::fs;
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

const HANDLER: &str = r#"
extern void may_throw(int);
extern "C" int run(int input) {
    try { may_throw(input); return 47; }
    catch (int x) { return x; }
    catch (...) { return 73; }
}
"#;
const DEAD: &str = r#"
extern "C" int unused(int x) {
    try { may_throw(x); return 6; }
    catch (...) { return 7; }
}
"#;
const STUB: &str = r#"
extern "C" int run(int);
void may_throw(int) {}
extern "C" { int _ZTIi = 1; }
extern "C" int __gxx_personality_v0(...) { return 0; }
extern "C" void* __cxa_begin_catch(void *arg) { return arg; }
extern "C" void __cxa_end_catch() {}
extern "C" void _start() {
    __asm__ volatile ("syscall" : : "a"(60), "D"(run(1)) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
"#;

fn run(cwd: &Path, cmd: &mut Command) {
    let output = cmd.current_dir(cwd).output().unwrap();
    assert!(output.status.success(), "{cmd:?} {output:?}");
}

fn compile(dir: &Path, compiler: &str, mode: &str, file: &str, code: &str) {
    let input = format!("{file}.cc");
    fs::write(dir.join(&input), code).unwrap();
    let mut cmd = Command::new(compiler);
    if compiler == "clang++" {
        cmd.arg("-fno-addrsig");
    }
    run(
        dir,
        cmd.args([
            "-c",
            "-O0",
            mode,
            "-ffunction-sections",
            "-fdata-sections",
            "-fno-stack-protector",
            "-fno-ident",
            "-fcf-protection=none",
            &input,
        ]),
    );
}

// Preserve the full g++ invocation, including the driver's defaults.
fn driver(dir: &Path, linker: &Path) -> Vec<OsString> {
    let shim = dir.join("ld.bfd");
    fs::write(
        &shim,
        r#"#!/bin/bash
set -eu
printf '%s\0' "$0" "$@" > argv
exec -a "$0" "$BALD_INTERNAL_TEST_GC_LINKER" "$@"
"#,
    )
    .unwrap();
    fs::set_permissions(shim, fs::Permissions::from_mode(0o755)).unwrap();
    run(
        dir,
        Command::new("g++").env("BALD_INTERNAL_TEST_GC_LINKER", linker).arg("-B").arg(dir).args([
            "-fuse-ld=bfd",
            "-fno-use-linker-plugin",
            "-nostdlib",
            "-static",
            "-Wl,--build-id=none,-e,_start,--no-incremental,--gc-sections,--no-fork,--eh-frame-hdr",
            "-o",
            "app",
            "handler.o",
            "stub.o",
        ]),
    );
    let bytes = fs::read(dir.join("argv")).unwrap();
    bytes.strip_suffix(&[0]).unwrap().split(|b| *b == 0).map(|s| OsString::from_vec(s.to_vec())).collect()
}

#[test]
fn direct_and_indirect_typed_handlers_are_live_only_for_reachable_code() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    for compiler in ["g++", "clang++"] {
        for mode in ["-fno-pie", "-fpic"] {
            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path();
            compile(dir, compiler, mode, "handler", &format!("{HANDLER}{DEAD}"));
            compile(dir, compiler, mode, "stub", STUB);
            let argv = if compiler == "g++" {
                driver(dir, &linker)
            } else {
                let args = [
                    "ld.lld",
                    "--no-fork",
                    "--no-incremental",
                    "--build-id=none",
                    "--gc-sections",
                    "-static",
                    "--eh-frame-hdr",
                    "-e",
                    "_start",
                    "-o",
                    "app",
                    "handler.o",
                    "stub.o",
                ];
                run(dir, Command::new(&linker).arg0(args[0]).args(&args[1..]));
                args.map(Into::into).to_vec()
            };
            let cmd = capture(dir, &argv).unwrap();
            let output = fs::read(dir.join("app")).unwrap();
            let coverage = validate_invocation(&cmd, &output).unwrap();
            assert_eq!(coverage.frames, 6);
            // Reparse the actual command with one extra argument. Leave every
            // byte of both the inputs and output alone.
            for flag in ["--threads=1", "--no-fork", "--stats", "--eh-frame-hdr", "--no-eh-frame-hdr", "--strip-all"] {
                let mut changed = argv.clone();
                changed.push(flag.into());
                let observed = validate_invocation(&capture(dir, &changed).unwrap(), &output);
                match flag {
                    "--no-eh-frame-hdr" => assert!(
                        matches!(observed,Err(Error::Contradiction(ref message)) if message.contains("PT_GNU_EH_FRAME")),
                        "{observed:?}"
                    ),
                    "--strip-all" => assert!(
                        matches!(observed,Err(Error::Contradiction(ref message)) if message.contains("strip mode")),
                        "{observed:?}"
                    ),
                    _ => assert_eq!(observed.unwrap(), coverage),
                }
            }
            assert_eq!(Command::new(dir.join("app")).status().unwrap().code(), Some(47));

            let image = parse(&output).unwrap();
            assert!(!image.symbols.iter().any(|s| s.name == b"unused"));
            let section = |name: &[u8]| *image.sections.iter().find(|s| s.name == name).unwrap();
            let frame = section(b".eh_frame");
            let table = section(b".gcc_except_table");
            let start = table.offset as usize;
            let source = fs::read(dir.join("handler.o")).unwrap();
            let handler = parse(&source).unwrap();
            let index = handler.sections.iter().position(|s| s.name == b".gcc_except_table.run").unwrap();
            assert_eq!(table.size, handler.sections[index].size);
            let field = handler.relas.iter().find(|r| r.section == index).unwrap().offset as usize;
            let cie = frame.data.windows(4).position(|w| w == b"zPLR").unwrap() - 9;
            let fde = cie + 4 + u32::from_le_bytes(frame.data[cie..cie + 4].try_into().unwrap()) as usize;
            let mut sites = vec![
                frame.offset as usize + cie + 19, // personality
                frame.offset as usize + fde + 17, // LSDA
                section(b".eh_frame_hdr").offset as usize + 16,
                start + 7,     // landing pad
                start + 8,     // action
                start + field, // type info
            ];
            if mode == "-fpic" {
                let slot = image.symbols.iter().find(|s| s.name == b"DW.ref.__gxx_personality_v0").unwrap();
                let data = image.sections[slot.section];
                sites.push((data.offset + slot.value - data.addr) as usize);
            }
            for at in sites {
                let mut bad = output.clone();
                bad[at] ^= 1;
                let result = validate_invocation(&cmd, &bad);
                assert!(matches!(result, Err(Error::Contradiction(_))), "{compiler} {mode} {at:#x}: {result:?}");
            }
        }
    }
}

#[test]
fn split_c_cleanup_cannot_reuse_the_first_lsda() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let sources = [
        (
            "handler.c",
            r#"
extern void may_throw(int);
extern void release(int *);
int run(int x) {
    int temp __attribute__((cleanup(release))) = x;
    may_throw(temp);
    return x;
}
"#,
        ),
        (
            "stub.c",
            r#"
extern int run(int);
void may_throw(int x) {}
void release(int *x) {}
int __gcc_personality_v0(void) { return 0; }
void _Unwind_Resume(void *unused) { __builtin_trap(); }
void _start(void) {
    __asm__ volatile ("syscall" : : "a"(60), "D"(run(19)) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
"#,
        ),
    ];
    for (name, code) in sources {
        fs::write(dir.join(name), code).unwrap();
        run(
            dir,
            Command::new("gcc").args([
                "-c",
                "-O2",
                "-fPIC",
                "-fexceptions",
                "-freorder-blocks-and-partition",
                "-fno-stack-protector",
                "-fcf-protection=none",
                "-fno-ident",
                name,
            ]),
        );
    }
    reject_redirected_cold_lsda(dir, &fs::canonicalize(linker).unwrap());
}

#[test]
fn the_cold_path_has_its_own_typed_handler_table() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(dir, "g++", "-fpic", "stub", STUB);
    fs::write(dir.join("handler.cc"), HANDLER).unwrap();
    run(
        dir,
        Command::new("g++").args([
            "-c",
            "-O2",
            "-fpic",
            "-freorder-blocks-and-partition",
            "-ffunction-sections",
            "-fdata-sections",
            "-fno-stack-protector",
            "-fcf-protection=none",
            "-fno-ident",
            "handler.cc",
        ]),
    );
    reject_redirected_cold_lsda(dir, &fs::canonicalize(linker).unwrap());
}

fn reject_redirected_cold_lsda(dir: &Path, linker: &Path) {
    let argv = driver(dir, linker);
    let cmd = capture(dir, &argv).unwrap();
    let output = fs::read(dir.join("app")).unwrap();
    validate_invocation(&cmd, &output).unwrap();
    let image = parse(&output).unwrap();
    let frame = image.sections.iter().find(|s| s.name == b".eh_frame").unwrap();
    let table = image.sections.iter().find(|s| s.name == b".gcc_except_table").unwrap();
    let cie = frame.data.windows(4).position(|w| w == b"zPLR").unwrap() - 9;
    let next = |at| at + 4 + u32::from_le_bytes(frame.data[at..at + 4].try_into().unwrap()) as usize;
    let site = next(next(cie)) + 17;
    let address = frame.addr + site as u64;
    let target = i32::from_le_bytes(frame.data[site..site + 4].try_into().unwrap());
    let second = address.checked_add_signed(target.into()).unwrap();
    assert!(table.addr < second && second < table.addr + table.size);
    let at = frame.offset as usize + site;
    let mut bad = output.clone();
    bad[at..at + 4].copy_from_slice(&((table.addr as i64 - address as i64) as i32).to_le_bytes());
    assert!(
        matches!(validate_invocation(&cmd, &bad), Err(Error::Contradiction(s)) if s.contains("wrong personality or LSDA"))
    );
}

#[test]
fn hosted_throw_typed_catch_and_catch_all_have_matching_metadata() {
    use bald_validate_elf::parse_pie;
    use bald_validate_frames::hosted::check_handler;
    use std::os::unix::fs::symlink;

    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    symlink(fs::canonicalize(linker).unwrap(), dir.join("ld.bfd")).unwrap();
    // Exercise both the typed action and the catch-all with the real
    // C++ unwinder. Execution complements the scoped translation check.
    compile(
        dir,
        "g++",
        "-fpic",
        "throw",
        r#"
extern "C" int run(int);
void may_throw(int x) {
    if (x > 0) throw x;
    if (x < 0) throw 'x';
}
int main() { return run(0) + run(11) + run(-1); }
"#,
    );
    for compiler in ["g++", "clang++"] {
        compile(dir, compiler, "-fpic", "handler", HANDLER);
        run(
            dir,
            Command::new("g++").arg("-B").arg(dir).args([
                "-fuse-ld=bfd",
                "-fno-use-linker-plugin",
                "-pie",
                "-Wl,--build-id=none,--no-incremental,--no-fork",
                "-o",
                "app",
                "handler.o",
                "throw.o",
            ]),
        );
        assert_eq!(Command::new(dir.join("app")).status().unwrap().code(), Some(131));
        let input = fs::read(dir.join("handler.o")).unwrap();
        let output = fs::read(dir.join("app")).unwrap();
        check_handler(&input, &output, b"run").unwrap();
        let elf = parse_pie(&output).unwrap();
        let section = |name: &[u8]| *elf.sections.iter().find(|s| s.name == name).unwrap();
        let frame = section(b".eh_frame");
        let cie = frame.data.windows(4).position(|w| w == b"zPLR").unwrap() - 9;
        let fde = cie + 4 + u32::from_le_bytes(frame.data[cie..cie + 4].try_into().unwrap()) as usize;
        let table = section(b".gcc_except_table");
        let original = parse(&input).unwrap();
        let type_field =
            original.relas.iter().find(|r| original.sections[r.section].name == b".gcc_except_table.run").unwrap();
        let mut sites = vec![
            frame.offset as usize + cie + 19,
            frame.offset as usize + fde + 17,
            frame.offset as usize + fde + 21,
            section(b".eh_frame_hdr").offset as usize + 16,
            table.offset as usize + 7,
            table.offset as usize + type_field.offset as usize,
        ];
        let pc32 = |s: bald_validate_elf::Section<'_>, at: usize| {
            let disp = i32::from_le_bytes(s.data[at..at + 4].try_into().unwrap());
            (s.addr + at as u64).checked_add_signed(disp.into()).unwrap()
        };
        let personality = pc32(frame, cie + 19);
        let ty = pc32(table, type_field.offset as usize);
        let relas = section(b".rela.dyn");
        for (i, r) in relas.data.as_chunks::<24>().0.iter().enumerate() {
            let addr = u64::from_le_bytes(r[..8].try_into().unwrap());
            if [personality, ty].contains(&addr) && r[8..12] == 1u32.to_le_bytes() {
                // R_X86_64_64
                let field = relas.offset as usize + 24 * i;
                sites.extend([field, field + 12, field + 16]);
            }
        }
        assert_eq!(sites.len(), 12);
        // Keep both handler cells and their relocations intact, then
        // direct an unrelated PLT write at one of the same locations.
        let mut bad = output.clone();
        let write = section(b".rela.plt").offset as usize;
        bad[write..write + 8].copy_from_slice(&personality.to_le_bytes());
        assert!(check_handler(&input, &bad, b"run").is_err());
        for at in sites {
            let mut bad = output.clone();
            bad[at] ^= 1;
            assert!(check_handler(&input, &bad, b"run").is_err(), "{compiler}: {at:#x}");
        }
    }
}

#[test]
fn optimized_cpp_exception_specifications_track_their_function_after_movement() {
    use bald_validate::{Options, validate};
    use bald_validate_invocation::{Driver, Icf};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("handler.cc"),
        r#"
extern void may_throw(int);
struct Guard { ~Guard(); };
extern "C" __attribute__((noinline)) int guarded(int x) throw(int,double) {
    may_throw(x);
    return x;
}
extern "C" int run(int x) {
    try { Guard g; return guarded(x); }
    catch (int) { return 42; }
    catch (...) { return -1; }
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("stub.cc"),
        STUB.to_owned()
            + r#"
struct Guard { ~Guard(); };
Guard::~Guard() {}
extern "C" { int _ZTId = 2; }
extern "C" void __cxa_call_unexpected(void*) { __builtin_trap(); }
extern "C" void _Unwind_Resume(void*) { __builtin_trap(); }
"#,
    )
    .unwrap();
    for compiler in ["g++", "clang++"] {
        run(
            dir,
            Command::new(compiler).args([
                "-std=c++14",
                "-Wno-deprecated",
                "-O2",
                "-ffunction-sections",
                "-fno-pie",
                "-fno-pic",
                "-fno-stack-protector",
                "-fcf-protection=none",
                "-c",
                "handler.cc",
                "stub.cc",
            ]),
        );
        let mut previous = None;
        for order in [["handler.o", "stub.o"], ["stub.o", "handler.o"]] {
            let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
                let mut candidate = Command::new(fs::canonicalize(path).unwrap());
                candidate.arg0("ld.lld").args(["--no-fork", "--no-incremental"]);
                candidate
            } else {
                Command::new("ld.lld")
            };
            let mut opts =
                Options { gc_sections: true, eh_frame_hdr: true, driver: Some(Driver::Lld), ..Default::default() };
            if compiler == "clang++" {
                ld.arg("--icf=safe");
                opts.icf = Some(Icf::Safe);
            }
            run(
                dir,
                ld.args(["--gc-sections", "--eh-frame-hdr", "-static", "--build-id=none", "-e", "_start", "-o", "app"])
                    .args(order),
            );
            let files = order.map(|name| fs::read(dir.join(name)).unwrap());
            let image = fs::read(dir.join("app")).unwrap();
            let check = |data: &[u8]| validate(&opts, &files.each_ref().map(Vec::as_slice), data);
            let report = check(&image).unwrap();
            let elf = parse(&image).unwrap();
            if compiler == "clang++" {
                assert!(report.folded > 0);
            } else {
                assert!(elf.symbols.iter().any(|s| s.name == b"guarded.cold"));
            }
            let sites = bald_validate_frames::initial_pc_sites(&elf).unwrap();
            let address = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap().value;
            let pointer = |pc: u64| {
                let (section, offset) = sites[&pc];
                (elf.sections[section].offset + offset + 9) as usize
            };
            // Clang can put the handler in .text.unlikely. It must be
            // covered by the folding plan, including its instruction bytes.
            if compiler == "clang++" {
                let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
                let at = text.offset + (address(b"__cxa_call_unexpected") - text.addr);
                let mut wrong = image.clone();
                wrong[at as usize] ^= 1;
                assert!(matches!(check(&wrong),Err(Error::Contradiction(s)) if s.contains("unrelocated byte")));
            }
            let pc = address(b"guarded");
            assert_ne!(previous.replace(pc), Some(pc));
            let field = pointer(pc);
            let other = pointer(address(b"run"));
            let mut wrong = image.clone();
            wrong.copy_within(other..other + 4, field);
            assert!(matches!(check(&wrong),Err(Error::Contradiction(s)) if s.contains("wrong personality or LSDA")));

            // Change just the second permitted type. The landing pad, chain,
            // type pointers and all native instructions still match.
            let table = elf.sections.iter().find(|s| s.name == b".gcc_except_table").unwrap();
            let target = u32::from_le_bytes(image[field..field + 4].try_into().unwrap());
            let start = (table.offset + (u64::from(target) - table.addr)) as usize;
            let spec = start + 3 + image[start + 2] as usize;
            assert_eq!(&image[spec..spec + 3], &[1, 2, 0]);
            let mut wrong = image.clone();
            wrong[spec + 1] = 1;
            assert!(matches!(check(&wrong),Err(Error::Contradiction(s)) if s.contains("unrelocated byte")));
        }
    }
}

#[test]
fn fixed_width_c_cleanup_fields_must_stay_inside_their_function() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let linker = fs::canonicalize(linker).unwrap();
    let args = ["ld.bfd", "--no-incremental", "-static", "-o", "app", "site.o"].map(OsString::from);
    let source = r#".text
.globl _start
.type _start,@function
_start:
.cfi_startproc
.cfi_personality 3,__gcc_personality_v0
.cfi_lsda 3,.Ll
.Lstart:
 nop
.Lend:
 ret
.Llanding:
 ret
.cfi_endproc
.size _start,.-_start
.globl __gcc_personality_v0
.type __gcc_personality_v0,@function
__gcc_personality_v0:
 ret
.size __gcc_personality_v0,.-__gcc_personality_v0
.section .gcc_except_table,"a",@progbits
.Ll:
 .byte 0xff,0xff,2,7
 .short .Lstart-_start,.Lend-.Lstart,.Llanding-_start
 .uleb128 0
.section .note.GNU-stack,"",@progbits
"#;
    for beyond_end in [false, true] {
        // Relink the corresponding bad input too. Mere byte equality
        // with the input would let this invalid landing pad through.
        let offset = if beyond_end { ".Llanding-_start+1" } else { ".Llanding-_start" };
        fs::write(dir.join("site.s"), source.replace(".Llanding-_start", offset)).unwrap();
        run(dir, Command::new("as").args(["--64", "-o", "site.o", "site.s"]));
        run(dir, Command::new(&linker).arg0("ld.bfd").args(&args[1..]));
        let result = validate_invocation(&capture(dir, &args).unwrap(), &fs::read(dir.join("app")).unwrap());
        if beyond_end {
            assert!(result.unwrap_err().to_string().contains("LSDA call site outside FDE"));
        } else {
            assert_eq!(result.unwrap().frames, 1);
        }
    }
}
