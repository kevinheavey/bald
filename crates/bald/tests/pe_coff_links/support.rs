//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use crate::lld_link_fixture::Image;
use bald_test_support_drivers::write_fixture;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use bald_test_support_lld::Flavor;
use bald_test_support_lld::{reference_lld, reference_lld_path};
use bald_test_support_pe::pe::P;
use bald_test_support_pe::pe::PeCommand;
use bald_test_support_pe::pe::has;
use bald_test_support_pe::pe::pe_command;
use bald_test_support_pe::pe::readobj;
use bald_test_support_pe::pe::run;
use bald_test_support_pe::pe::tools;
use std::ffi::OsStr;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::process::Output;

/// GNU ld 2.44 for x86_64 MinGW, the GNU personality's reference.
pub(crate) const GNU_LD: &str = "/opt/bald-test/binutils-2.44-x86_64-w64-mingw32/bin/x86_64-w64-mingw32-ld";

pub(crate) fn bald_as(t: &P, name: &str) -> PathBuf {
    let dir = t.path("bald-bin");
    std::fs::create_dir_all(&dir).unwrap();
    bald_test_support_base::bald_as(&dir, name)
}

pub(crate) fn bald_command(t: &P, name: &str) -> Command {
    let mut command = Command::new(bald_test_support_base::bald_as(t.dir.path(), name));
    command.env("BALD_CACHE", "0");
    command
}

pub(crate) fn assemble(t: &P, name: &str, source: &str) {
    std::fs::write(t.path(&format!("{name}.s")), source).unwrap();
    command_in("llvm-mc", t.dir.path())
        .args(["-filetype=obj", "-triple", "x86_64-pc-windows-msvc", &format!("{name}.s")])
        .args(["-o", &format!("{name}.obj")])
        .checked_output();
}

/// Write `source` as `name` and compile it with clang for x86-64 MSVC.
pub(crate) fn cc(t: &P, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let path = write_fixture(t.path(name), source);
    let object = path.with_extension("obj");
    run(Command::new("clang")
        .args(["--target=x86_64-pc-windows-msvc", "-O1", "-c"])
        .args(flags)
        .input_output(&path, &object));
    object
}

/// Write `source` as `name` and compile it with clang for `target`.
pub(crate) fn cc_for(t: &P, target: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let path = write_fixture(t.path(name), source);
    let object = path.with_extension("obj");
    let driver = if name.ends_with(".cpp") { "clang++" } else { "clang" };
    run(Command::new(driver)
        .arg(format!("--target={target}"))
        .args(["-O1", "-c"])
        .args(flags)
        .input_output(&path, &object));
    object
}

pub(crate) fn lld_tools(extra: &[&str]) -> bool {
    if !reference_lld_path(Flavor::LldLink).is_file() {
        eprintln!("skipping: no reference lld-link");
        return false;
    }
    clang_tools(extra)
}

fn tool_available(tool: &str) -> bool {
    if !has(tool) {
        eprintln!("skipping: {tool} missing");
        return false;
    }
    true
}

pub(crate) fn clang_tools(extra: &[&str]) -> bool {
    ["clang", "llvm-readobj"].iter().chain(extra).copied().all(tool_available)
}

/// A tiny CRT: runs the `.CRT$XCU` constructors, then exits with `pmain()`.
pub(crate) const CONSTRUCTOR_RUNTIME: &str = r#"
#pragma section(".CRT$XCA",read)
#pragma section(".CRT$XCZ",read)
typedef void (*fp)(void);
__declspec(allocate(".CRT$XCA")) fp xc_a[1] = {0};
__declspec(allocate(".CRT$XCZ")) fp xc_z[1] = {0};
__declspec(dllimport) void* __stdcall GetStdHandle(unsigned long);
__declspec(dllimport) int __stdcall WriteFile(void*,const void*,unsigned long,unsigned long*,void*);
__declspec(dllimport) void __stdcall ExitProcess(unsigned);
void say(const char*s){unsigned long n=0,w;while(s[n])n++;WriteFile(GetStdHandle((unsigned long)-11),s,n,&w,0);WriteFile(GetStdHandle((unsigned long)-11),"\n",1,&w,0);}
int pmain(void);
void mainCRTStartup(void){char*volatile a=(char*)(xc_a+1);char*volatile z=(char*)xc_z;for(;a<z;a+=sizeof(fp)){fp f=*(fp*)a;if(f)f();}ExitProcess(pmain());}
"#;

pub(crate) fn constructor_runtime(t: &P) -> PathBuf {
    cc(t, "rt.c", CONSTRUCTOR_RUNTIME, &[])
}

pub(crate) fn constructor_imports(t: &P) -> PathBuf {
    t.import_lib("kernel32", &["ExitProcess", "GetStdHandle", "WriteFile"]).unwrap()
}

/// A member defining `impl_<letter>` with a `.CRT$XCU` constructor that
/// prints `ctor <letter>`.
pub(crate) fn constructor_member(t: &P, letter: &str, flags: &[&str]) -> PathBuf {
    let source = format!(
        "#pragma section(\".CRT$XCU\",read)\nvoid say(const char*);\n\
         int impl_{letter}(void) {{ return 1; }}\n\
         static void ctor(void) {{ say(\"ctor {letter}\"); }}\n\
         __declspec(allocate(\".CRT$XCU\")) __attribute__((used)) static void (*ctor_ptr)(void) = ctor;\n"
    );
    cc(t, &format!("{letter}.c"), &source, flags)
}

/// `impl.lib` with one member per letter (archived `f d b e a c`), each
/// defining `impl_<letter>` and a constructor printing `ctor <letter>`.
pub(crate) fn constructor_library(t: &P) -> PathBuf {
    let members = ["f", "d", "b", "e", "a", "c"].map(|letter| constructor_member(t, letter, &[]));
    t.llvm_lib("impl.lib", &members.each_ref().map(PathBuf::as_path))
}

/// Link both images and emit a map beside each for checking constructor order.
pub(crate) fn constructor_images(t: &P, stem: &str, inputs: &[&Path]) -> [PathBuf; 2] {
    linkers(t).map(|(mut command, who)| {
        let out = t.path(&format!("{stem}.{who}.exe"));
        let output = command
            .current_dir(t.dir.path())
            .args(["/entry:mainCRTStartup", "/subsystem:console", "/nodefaultlib"])
            .path_arg("/out", &out)
            .path_arg("/map", &out.with_extension("map"))
            .args(inputs)
            .output()
            .unwrap();
        assert!(output.status.success(), "{who}: {}", String::from_utf8_lossy(&output.stderr));
        out
    })
}

/// Exit status and standard output of `image` under Wine (or natively).
pub(crate) fn execute(image: &Path) -> Option<(i32, String)> {
    pe_command(image).map(|mut command| {
        let output = command.env("WINEDEBUG", "-all").output().unwrap();
        (output.status.code().unwrap_or(-1), String::from_utf8_lossy(&output.stdout).replace('\r', ""))
    })
}

/// Read the actual `.CRT$XCU` pointer words; the map identifies their
/// functions and archive members without requiring a Windows runner.
pub(crate) fn constructor_order(image: &Path) -> String {
    constructor_order_by(image, |symbol, member| {
        let symbol = ["ctor", "ctor_ptr"].into_iter().find(|kind| *kind == symbol)?;
        Some((symbol, member.chars().next()?))
    })
}

/// [`constructor_order`] with `row` naming a map line's symbol (`ctor` or
/// `ctor_ptr`) and label from its symbol and member names.
pub(crate) fn constructor_order_by(image: &Path, row: impl Fn(&str, &str) -> Option<(&'static str, char)>) -> String {
    let bytes = std::fs::read(image).unwrap();
    let u16_at = |at| u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap());
    let u32_at = |at| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let u64_at = |at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let coff = u32_at(0x3c) as usize + 4;
    let optional = coff + 20;
    assert_eq!(u16_at(optional), 0x20b, "the fixture is PE32+");
    let image_base = u64_at(optional + 24);
    let sections = optional + u16_at(coff + 16) as usize;
    let file_offset = |address: u64| {
        let rva = address.checked_sub(image_base).unwrap();
        for index in 0..u16_at(coff + 2) as usize {
            let section = sections + index * 40;
            let base = u32_at(section + 12) as u64;
            let length = u32_at(section + 16) as u64;
            if rva >= base && rva - base < length {
                return (u32_at(section + 20) as u64 + rva - base) as usize;
            }
        }
        panic!("constructor pointer address outside initialized PE sections");
    };
    let map = std::fs::read_to_string(image.with_extension("map")).unwrap();
    let rows: Vec<_> = map
        .lines()
        .filter_map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            let address = u64::from_str_radix(fields.get(2)?, 16).ok()?;
            let (symbol, label) = row(fields.get(1)?, fields.get(3)?.rsplit([':', '/', '\\']).next()?)?;
            Some((symbol, address, label))
        })
        .collect();
    let mut slots: Vec<_> = rows.iter().filter(|row| row.0 == "ctor_ptr").map(|row| row.1).collect();
    slots.sort_unstable();
    slots
        .into_iter()
        .map(|slot| {
            let target = u64_at(file_offset(slot));
            rows.iter().find(|row| row.0 == "ctor" && row.1 == target).expect("pointer names a constructor").2
        })
        .collect()
}
/// Whether `image`'s code contains `needle` (an `llvm-objdump -d` line part).
pub(crate) fn disassembly_has(image: &Path, needle: &str) -> bool {
    run(Command::new("llvm-objdump").arg("-d").arg(image)).contains(needle)
}

/// Exit status of `image` under Wine (or natively), if a runner exists.
pub(crate) fn exit_code(image: &Path) -> Option<i32> {
    pe_command(image).map(|mut command| command.output().unwrap().status.code().unwrap_or(-1))
}

/// The names in a DLL's export table, sorted.
pub(crate) fn exports(dll: &Path) -> Vec<String> {
    let text = run(Command::new("llvm-readobj").arg("--coff-exports").arg(dll));
    let mut names: Vec<String> =
        text.lines().filter_map(|line| line.trim().strip_prefix("Name: ")).map(str::to_owned).collect();
    names.sort();
    names
}

pub(crate) fn gcc(t: &P, name: &str, source: &str) {
    write_fixture(t.path(&format!("{name}.c")), source);
    run(command_in("x86_64-w64-mingw32-gcc", t.path("")).args(["-O1", "-c", &format!("{name}.c")]));
}

pub(crate) fn gnu_pe_link(t: &P, args: &[&str]) -> Output {
    uncached_in(bald_test_support_base::bald_executable(), t.dir.path())
        .args(["-flavor", "ld.bfd", "--no-fork"])
        .args(args)
        .checked_output()
}

pub(crate) fn gnu_ld() -> PathBuf {
    std::env::var_os("BALD_REFERENCE_MINGW_LD").map_or_else(|| PathBuf::from(GNU_LD), PathBuf::from)
}

pub(crate) fn gnu_link_both(t: &P, stem: &str, args: &[impl AsRef<OsStr>]) -> [(PathBuf, Output); 2] {
    let link = bald_test_support_base::bald_as(t.dir.path(), "x86_64-w64-mingw32-ld");
    [(Command::new(gnu_ld()), "ref"), (Command::new(&link), "bald")].map(|(mut command, who)| {
        let out = t.path(&format!("{stem}.{who}.exe"));
        let output =
            command.env("BALD_CACHE", "0").current_dir(t.dir.path()).args(args).arg("-o").arg(&out).output().unwrap();
        (out, output)
    })
}

pub(crate) fn have(extra: &[&str]) -> bool {
    if !tools() {
        eprintln!("skipping: clang or llvm-readobj missing");
        return false;
    }
    extra.iter().copied().all(tool_available)
}

/// The GNU-personality tools (MinGW gcc/ar/dlltool, GNU ld 2.44), or a skip.
pub(crate) fn have_mingw() -> bool {
    have_mingw_tools(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-ar", "x86_64-w64-mingw32-dlltool", "llvm-nm"])
}

pub(crate) fn have_mingw_tools(tools: &[&str]) -> bool {
    if !tools.iter().copied().all(tool_available) {
        return false;
    }
    if !gnu_ld().exists() {
        eprintln!("skipping: {} missing", gnu_ld().display());
        return false;
    }
    true
}

/// The `Symbol:` names of each import descriptor, as (DLL, name) pairs.
pub(crate) fn imported(image: &Path) -> Vec<(String, String)> {
    let text = run(Command::new("llvm-readobj").arg("--coff-imports").arg(image));
    let mut out = Vec::new();
    let mut dll = String::new();
    for line in text.lines().map(str::trim) {
        if let Some(rest) = line.strip_prefix("Name: ") {
            dll = rest.to_owned();
        } else if let Some(rest) = line.strip_prefix("Symbol: ") {
            out.push((dll.clone(), rest.split(' ').next().unwrap_or("").to_owned()));
        }
    }
    out
}

/// DLL names of an image's import descriptors, in directory order.
pub(crate) fn imported_dlls(image: &Path) -> Vec<String> {
    readobj(&["--coff-imports"], image)
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name: "))
        .map(str::to_string)
        .collect()
}

pub(crate) fn link(t: &P, linker: &Path, args: &[&str]) {
    run(command_in(linker, t.path("")).args(args).env("BALD_CACHE", "0"));
}

/// Link with `linker` (lld-link) as a console program entered at `mainCRTStartup`.
pub(crate) fn lld_link(linker: &Path, out: &Path, args: &[&str], inputs: &[&Path]) -> Output {
    Command::new(linker)
        .args(["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:mainCRTStartup"])
        .path_arg("/out", out)
        .args(args)
        .args(inputs)
        .env("BALD_CACHE", "0")
        .output()
        .unwrap()
}

/// Require both links to succeed and return the two images in reference, bald order.
#[track_caller]
pub(crate) fn linked_images(results: [(PathBuf, Output); 2]) -> [PathBuf; 2] {
    let [(reference, ref_out), (bald, bald_out)] = results;
    assert!(ref_out.status.success(), "reference: {}", String::from_utf8_lossy(&ref_out.stderr));
    assert!(bald_out.status.success(), "bald: {}", String::from_utf8_lossy(&bald_out.stderr));
    [reference, bald]
}

/// When both images can run, check the reference result and require bald to match it.
#[track_caller]
pub(crate) fn assert_exit_codes(reference: &Path, bald: &Path, want: i32, context: std::fmt::Arguments<'_>) {
    if let (Some(expected), Some(actual)) = (exit_code(reference), exit_code(bald)) {
        assert_eq!(expected, want);
        assert_eq!(actual, expected, "{context}");
    }
}

pub(crate) fn linkers(t: &P) -> [(Command, &'static str); 2] {
    let mut bald = t.as_lld_link();
    bald.env("BALD_CACHE", "0");
    [(reference_lld(Flavor::LldLink), "ref"), (bald, "bald")]
}

/// Link a console program entered at main in the test directory.
pub(crate) fn link_console(
    t: &P,
    command: &mut Command,
    stem: &str,
    who: &str,
    args: &[&str],
    inputs: &[&Path],
) -> (PathBuf, Output) {
    let image = t.path(&format!("{stem}.{who}.exe"));
    let output = command
        .current_dir(t.dir.path())
        .args(["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:main"])
        .path_arg("/out", &image)
        .args(args)
        .args(inputs)
        .output()
        .unwrap();
    (image, output)
}

/// An address and symbol name in an /lldmap or -Map record.
pub(crate) fn map_symbol(line: &str) -> Option<(u64, &str)> {
    let mut fields = line.split_whitespace();
    let address = u64::from_str_radix(fields.next()?, 16).ok()?;
    let name = fields.nth(2)?;
    if fields.next().is_some() || name.contains(':') {
        return None;
    }
    Some((address, name))
}

pub(crate) fn link_both(t: &P, stem: &str, ext: &str, args: &[impl AsRef<OsStr>]) -> [(PathBuf, Output); 2] {
    linkers(t).map(|(mut command, who)| {
        let out = t.path(&format!("{stem}.{who}.{ext}"));
        let output = command.current_dir(t.dir.path()).path_arg("/out", &out).args(args).output();
        (out, output.unwrap())
    })
}

/// Compile MinGW C `source` as `name` into `name.o`.
pub(crate) fn mingw_cc(t: &P, name: &str, source: &str) -> PathBuf {
    let path = write_fixture(t.path(name), source);
    let object = path.with_extension("o");
    run(Command::new("x86_64-w64-mingw32-gcc").args(["-O1", "-c"]).input_output(&path, &object));
    object
}

pub(crate) fn mc_tools(extra: &[&str]) -> bool {
    ["llvm-mc", "llvm-readobj"].iter().chain(extra).copied().all(tool_available)
}

/// Check GNU ld first when installed, and always check bald.
pub(crate) fn gnu_outputs<'a>(
    bald: &'a Path,
    names: [&'static str; 2],
) -> impl Iterator<Item = (&'a Path, &'static str)> {
    [reference(), Some(bald)].into_iter().zip(names).filter_map(|(linker, name)| Some((linker?, name)))
}

pub(crate) fn reference() -> Option<&'static Path> {
    let path = Path::new(GNU_LD);
    path.is_file().then_some(path)
}

pub(crate) fn text(output: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr))
}

/// Assemble `source` for `x86_64-pc-windows-msvc` into `<name>.obj`.
pub(crate) fn x64(t: &P, name: &str, source: &str) -> PathBuf {
    t.assemble(name, "x86_64-pc-windows-msvc", source)
}

/// The section header names, in header order.
pub(crate) fn header_section_names(image: &Path) -> Vec<String> {
    Image::read(image).sections.into_iter().map(|section| String::from_utf8(section.name).unwrap()).collect()
}

/// The image's section names in header order.
pub(crate) fn section_names(image: &Path) -> Vec<String> {
    readobj(&["--sections"], image)
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name: "))
        .map(|name| name.split(' ').next().unwrap().to_string())
        .collect()
}

/// A kernel32 import library with `ExitProcess` at `lib`, from `dlltool`
/// (the program and its leading arguments).
pub(crate) fn kernel32_import(t: &P, dlltool: &str, flags: &[&str], lib: &Path) {
    write_fixture(t.path("k32.def"), "LIBRARY kernel32.dll\nEXPORTS\nExitProcess\n");
    run(Command::new(dlltool).args(flags).arg("-d").arg(t.path("k32.def")).arg("-l").arg(lib));
}

/// Run bald as `lld-link` in the test directory with `args`; it must
/// succeed. Returns its stderr.
pub(crate) fn bald_lld_link_ok(t: &P, args: &[&str]) -> String {
    let output = t.as_lld_link().env("BALD_CACHE", "0").current_dir(t.dir.path()).args(args).output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "bald lld-link failed: {stderr}");
    stderr
}

/// An entry point calling f2 and f3, an archive that provides a strong f0,
/// one that supplies its own weak f0, and the kernel32 import used to exit.
pub(crate) fn weak_default_inputs(t: &P, w_flags: &[&str]) -> [PathBuf; 4] {
    let kernel32 = t.import_lib("kernel32", &["ExitProcess"]).unwrap();
    let m = cc(
        t,
        "m.c",
        "__declspec(dllimport) void __stdcall ExitProcess(unsigned);\n\
         int f2(void);\nint f3(void);\n\
         void start(void) { ExitProcess(f2() + f3()); }\n",
        &[],
    );
    let s = cc(t, "s.c", "int f0(void) { return 77; }\n", &[]);
    let w = cc(t, "w.c", "__attribute__((weak)) int f0(void) { return 2; }\nint f2(void) { return 6; }\n", w_flags);
    let w2 = cc(t, "w2.c", "int f0(void);\nint f3(void) { return f0() * 10; }\n", &[]);
    let s_lib = t.llvm_lib("s.lib", &[&s]);
    let w_lib = t.llvm_lib("w.lib", &[&w, &w2]);
    [m, s_lib, w_lib, kernel32]
}

pub(crate) fn lto_tools() -> bool {
    tools() && ["clang++", "llvm-dlltool"].iter().all(|tool| Command::new(tool).arg("--version").output().is_ok())
}

#[track_caller]
pub(crate) fn lto_link_both(t: &P, tag: &str, inputs: &[&Path], failure: std::fmt::Arguments<'_>) -> [PathBuf; 2] {
    let [(reference, expected), (bald, actual)] = linkers(t).map(|(mut command, who)| {
        let image = t.path(&format!("{tag}.{who}.exe"));
        let output = command
            .current_dir(t.dir.path())
            .args(["/entry:mainCRTStartup", "/subsystem:console", "/nodefaultlib"])
            .path_arg("/out", &image)
            .args(inputs)
            .output()
            .unwrap();
        (output, image)
    });
    assert!(reference.status.success(), "reference: {}", String::from_utf8_lossy(&reference.stderr));
    assert!(bald.status.success(), "{failure}: {}", String::from_utf8_lossy(&bald.stderr));
    [expected, actual]
}

/// Require a successful bald run whenever the reference can run.
#[track_caller]
pub(crate) fn assert_lto_exit(reference: &Path, bald: &Path, want: i32, context: std::fmt::Arguments<'_>) {
    if let Some(code) = exit_code(reference) {
        assert_eq!(code, want, "reference run");
        assert_eq!(exit_code(bald), Some(want), "{context}");
    }
}
