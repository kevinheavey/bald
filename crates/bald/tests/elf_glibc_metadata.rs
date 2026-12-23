//! ELF metadata contracts adapted from glibc's elf build checks.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::glibc::link_image;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, file: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let mut command = with_bald("cc", t);
    command.current_dir(t.dir.path()).args(inputs).args(flags);
    link_image(t, file, &mut command, &format!("link ELF metadata fixture {file}"))
}

const PIC_SOURCE: &str = r#"
static int storage;
static __attribute__((constructor)) void init(void) { storage = 31; }
static __attribute__((destructor)) void fini(void) { storage = 0; }
int exported(void) { return storage; }
"#;

fn pic_library(t: &mut TestDir) -> PathBuf {
    let object = t.obj("library.c", PIC_SOURCE, &["-fPIC"]);
    link(t, "library.so", &[&object], &["-shared", "-Wl,-soname,library.so"])
}

#[test]
fn check_textrel() {
    let mut t = TestDir::new();
    let library = pic_library(&mut t);
    let tags = readelf_stdout(&["-Wd"], &library);
    assert!(tags.contains("(SONAME)") && tags.contains("(INIT_ARRAY)"), "{tags}");
    assert!(
        !tags.lines().any(|line| line.contains("(TEXTREL)") || line.split_whitespace().any(|word| word == "TEXTREL")),
        "{tags}"
    );
}

#[test]
fn check_initfini() {
    let mut t = TestDir::new();
    let library = pic_library(&mut t);
    let symbols = readelf_stdout(&["-W", "--dyn-syms"], &library);
    assert!(symbols.lines().any(|line| line.ends_with(" exported")), "{symbols}");
    assert!(
        !symbols.lines().any(|line| matches!(line.split_whitespace().nth(7), Some("_init" | "_fini"))),
        "{symbols}"
    );
    let dynamic = readelf_stdout(&["-Wd"], &library);
    assert!(dynamic.contains("(INIT)") && dynamic.contains("(FINI)"), "{dynamic}");
    assert!(dynamic.contains("(INIT_ARRAY)") && dynamic.contains("(FINI_ARRAY)"), "{dynamic}");
}

#[test]
fn check_wx_segment() {
    let mut t = TestDir::new();
    let library = pic_library(&mut t);
    let main = t.obj("main.c", "int exported(void); int main(void) {return exported() != 31;}", &["-fPIE"]);
    let exe = link(&t, "safe-layout", &[&main, &library], &["-pie", "-Wl,-rpath,$ORIGIN"]);
    for image in [&library, &exe] {
        let headers = readelf_stdout(&["-Wl"], image);
        let loads = headers.lines().filter(|line| line.trim_start().starts_with("LOAD ")).collect::<Vec<_>>();
        assert!(!loads.is_empty(), "{headers}");
        for load in loads {
            let flags = load.split_whitespace().skip(6).collect::<Vec<_>>();
            assert!(flags.len() >= 2, "malformed load header: {load}");
            let flags = flags[..flags.len() - 1].concat();
            assert!(!(flags.contains('W') && flags.contains('E')), "{load}");
        }
    }
    Command::new(exe).checked_as("run default hardened load layout");
}

#[test]
fn check_execstack() {
    let mut t = TestDir::new();
    let body = ".text\n.globl exported\n.type exported,@function\nexported: ret\n";
    for (name, note, expected) in [("nonexec", "", false), ("exec", "x", true)] {
        let source = format!("{body}.section .note.GNU-stack,\"{note}\",@progbits\n");
        let obj = t.object(&format!("{name}.s"), &source);
        let so = link(&t, &format!("{name}.so"), &[&obj], &["-shared"]);
        let headers = readelf_stdout(&["-Wl"], &so);
        let stack = headers.lines().find(|line| line.trim_start().starts_with("GNU_STACK ")).unwrap();
        let flags = stack.split_whitespace().nth(6).expect("GNU_STACK flags");
        assert!(flags.contains('W'));
        assert_eq!(flags.contains('E'), expected, "{stack}");
    }
}

const RELR_TABLE: &str = r#"
static int left = 12, right = 30;
static int *volatile pointers[] = {&left, &right, 0, &right, &left, 0, 0, &right};
int check_table(void) {
    if (pointers[0] != &left || pointers[1] != &right || pointers[2] != 0
        || pointers[3] != &right || pointers[4] != &left || pointers[5] != 0
        || pointers[6] != 0 || pointers[7] != &right) return -1;
    return *pointers[0] + *pointers[1];
}
"#;

fn relr_module(dependency: Option<bool>) {
    let mut t = TestDir::new();
    let mut source = RELR_TABLE.to_owned();
    let mut providers = Vec::new();
    if let Some(versioned) = dependency {
        let ext = t.obj("provider.c", "int extra(void) { return 100; }", &["-fPIC"]);
        let mut options = vec!["-shared", "-nostdlib", "-Wl,-soname,provider.so,-z,pack-relative-relocs"];
        if versioned {
            t.write("versions.map", "PROVIDER_1 { global: extra; local: *; };");
            options.push("-Wl,--version-script=versions.map");
        }
        providers.push(link(&t, "provider.so", &[&ext], &options));
        source.push_str("int extra(void); int relr_check(void) { return check_table() + extra(); }");
    } else {
        source.push_str("int relr_check(void) { return check_table(); }");
    }
    let obj = t.obj("packed.c", &source, &["-fPIC"]);
    let inputs = std::iter::once(obj.as_path()).chain(providers.iter().map(PathBuf::as_path)).collect::<Vec<_>>();
    let image = link(
        &t,
        "packed.so",
        &inputs,
        &["-shared", "-nostdlib", "-Wl,-soname,packed.so,-z,pack-relative-relocs,-rpath,$ORIGIN"],
    );
    let tags = readelf_stdout(&["-Wd"], &image);
    for tag in ["(RELR)", "(RELRSZ)", "(RELRENT)"] {
        assert!(tags.contains(tag), "{tags}");
    }
    assert_eq!(tags.contains("(NEEDED)"), dependency.is_some(), "{tags}");
    assert_eq!(tags.contains("(VERNEED)"), dependency == Some(true), "{tags}");
    assert!(!tags.contains("libc.so"), "{tags}");
    let main = t.obj(
        "program.c",
        "#include <stdio.h>\nint relr_check(void); int main(void) {printf(\"%d\\n\", relr_check());}",
        &["-fPIE"],
    );
    let exe = link(&t, "packed-program", &[&main, &image], &["-pie", "-Wl,-rpath,$ORIGIN"]);
    let result = Command::new(exe).checked_as("run RELR DSO with minimal dynamic metadata");
    assert_eq!(result.stdout, if dependency.is_some() { b"142\n".as_slice() } else { b"42\n".as_slice() });
}

#[test]
fn tst_relr2() {
    relr_module(None);
}

#[test]
fn tst_relr3() {
    relr_module(Some(false));
}

#[test]
fn tst_relr4() {
    relr_module(Some(true));
}

#[test]
fn check_tst_relr_pie() {
    let mut t = TestDir::new();
    let main = t.obj("program.c", &format!("{RELR_TABLE}\nint main(void) {{return check_table() != 42;}}"), &["-fPIE"]);
    let exe = link(&t, "packed-pie", &[&main], &["-pie", "-Wl,-z,pack-relative-relocs"]);
    let versions = readelf_stdout(&["-WV"], &exe);
    let libc = versions.split("File: libc.so.6").nth(1).expect("PIE must record a libc version requirement");
    let libc = libc.split("File:").next().unwrap();
    assert!(libc.contains("GLIBC_ABI_DT_RELR"), "{versions}");
    assert!(readelf_stdout(&["-Wd"], &exe).contains("(RELR)"));
    Command::new(exe).checked_as("run PIE with GLIBC_ABI_DT_RELR");
}

fn nolink_libc(explicit_loader_dependency: bool) {
    let mut t = TestDir::new();
    let hosted = t.obj("hosted.c", "int main(void) {return 0;}", &["-fPIE"]);
    let hosted = link(&t, "hosted", &[&hosted], &["-pie"]);
    let headers = readelf_stdout(&["-Wl"], &hosted);
    let loader = headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
        .expect("hosted PIE should contain a dynamic interpreter");
    let object = t.object(
        "start.s",
        ".text\n.globl _start\n_start:\nmov $231, %eax\nxor %edi, %edi\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n");
    let interp = format!("-Wl,--dynamic-linker={loader}");
    let mut flags = vec!["-nostdlib", "-pie", &interp, "-Wl,--no-as-needed"];
    if explicit_loader_dependency {
        flags.push(loader);
    }
    let exe = link(&t, "no-libc", &[&object], &flags);
    let dynamic = readelf_stdout(&["-Wd"], &exe);
    assert!(!dynamic.contains("libc.so"), "{dynamic}");
    assert_eq!(dynamic.matches("(NEEDED)").count(), usize::from(explicit_loader_dependency), "{dynamic}");
    Command::new(exe).checked_as("run dynamic process with no libc dependency");
}

#[test]
fn tst_nolink_libc_1() {
    // glibc 2.41 behaviour: a GNU ld 2.44 link fails it alike on glibc 2.39.
    skip_unless!(bald_test_support_dynamic::loader_probe::glibc_at_least(2, 41));
    nolink_libc(true);
}

#[test]
fn tst_nolink_libc_2() {
    nolink_libc(false);
}

#[test]
fn tst_main1() {
    let mut t = TestDir::new();
    let source = "#include <stdio.h>\nint main(void) { puts(\"DSO main\"); return 0; }";
    let dso_main = t.obj("dso.c", source, &["-fPIC"]);
    let library = link(&t, "main.so", &[&dso_main], &["-shared", "-Wl,-soname,main.so"]);
    let empty = t.object("empty.c", "");
    let exe = link(&t, "dso-entry", &[&empty, &library], &["-no-pie", "-Wl,-rpath,$ORIGIN"]);
    assert_eq!(output_ok(&mut Command::new(exe), "run main defined in a shared object").stdout, b"DSO main\n");
}

fn nodeps(opened: bool) {
    let mut t = TestDir::new();
    let object = t.obj(
        "pointers.c",
        r#"
#include <string.h>
void *copy_ptr = memcpy;
void *move_ptr = memmove;
void *set_ptr = memset;
int verify(void) {
    char data[4] = {0}, a[4] = {1,2,3,4};
    void *(*copy)(void *, const void *, size_t) = copy_ptr;
    void *(*move)(void *, const void *, size_t) = move_ptr;
    void *(*set)(void *, int, size_t) = set_ptr;
    copy(data, a, 4);
    move(data, data+1, 3);
    set(data+3, 5, 1);
    return data[0] == 2 && data[1] == 3 && data[2] == 4 && data[3] == 5;
}
"#,
        &["-fPIC"],
    );
    let dso = link(&t, "nodeps.so", &[&object], &["-shared", "-nostdlib", "-Wl,-soname,nodeps.so"]);
    assert!(!readelf_stdout(&["-Wd"], &dso).contains("(NEEDED)"));
    let program = if opened {
        let empty = t.obj("empty.c", "", &["-fPIC"]);
        link(
            &t,
            "opened.so",
            &[&empty],
            &["-shared", "-nostdlib", "-Wl,--no-as-needed,-rpath,$ORIGIN", "-lc", "-L.", "-l:nodeps.so"],
        );
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *handle = dlopen("opened.so", RTLD_NOW);
    if (!handle) { fputs(dlerror(), stderr); return 1; }
    int (*verify)(void) = dlsym(handle, "verify");
    if (!verify) return 2;
    printf("%d\n", verify());
    return dlclose(handle);
}
"#
    } else {
        "#include <stdio.h>\nint verify(void); int main(void) {printf(\"%d\\n\", verify());}"
    };
    let main = t.obj("entry.c", program, &["-fPIE"]);
    let exe = if opened {
        link(&t, "entry", &[&main], &["-pie", "-ldl", "-Wl,-rpath,$ORIGIN"])
    } else {
        link(&t, "entry", &[&main], &["-pie", "-Wl,-rpath,$ORIGIN,--no-as-needed", "-lc", "-L.", "-l:nodeps.so"])
    };
    assert_eq!(
        output_ok(&mut Command::new(exe), "initialize IFUNC references in a DSO without explicit libc linkage").stdout,
        b"1\n"
    );
}

#[test]
fn tst_nodeps1() {
    nodeps(false);
}

#[test]
fn tst_nodeps2() {
    nodeps(true);
}

fn installed_libc() -> PathBuf {
    let output = Command::new("cc").arg("-print-file-name=libc.so.6").checked_as("locate glibc libc.so.6");
    PathBuf::from(String::from_utf8(output.stdout).unwrap().trim())
}

fn runtime_loader(t: &mut TestDir) -> PathBuf {
    let object = t.obj("marker.c", "int main(void) {return 0;}", &["-fPIE"]);
    let program = link(t, "interpreter", &[&object], &["-pie"]);
    let headers = readelf_stdout(&["-Wl"], &program);
    PathBuf::from(
        headers
            .lines()
            .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
            .unwrap(),
    )
}

fn version_definition(path: &Path, name: &str, need: bool) {
    let versions = readelf_stdout(&["-WV"], path);
    let (definitions, requirements) = versions.split_once("Version needs section").unwrap_or((&versions, ""));
    let section = if need { requirements } else { definitions };
    assert!(
        section.lines().any(|line| line
            .split_whitespace()
            .collect::<Vec<_>>()
            .windows(2)
            .any(|fields| fields == ["Name:", name])),
        "{name} missing in {}",
        path.display()
    );
}

#[test]
fn check_abi_version_libc() {
    const ABI: &str = "GLIBC_ABI_DT_RELR";
    version_definition(&installed_libc(), ABI, false);
    let mut t = TestDir::new();
    let obj = t.obj(
        "main.c",
        "static int value = 42; int *volatile ptr = &value; int main(void) {return *ptr != 42;}",
        &["-fPIE"],
    );
    let exe = link(&t, "relr", &[&obj], &["-pie", "-Wl,-z,pack-relative-relocs"]);
    version_definition(&exe, ABI, true);
    Command::new(exe).checked_as("run a Bald-linked consumer of GLIBC_ABI_DT_RELR");
}

#[test]
fn check_gnu2_tls() {
    let libc = installed_libc();
    let definitions = readelf_stdout(&["-WV"], &libc);
    skip_unless!(
        definitions.contains("GLIBC_ABI_GNU2_TLS"),
        "skipping: GNU2 ABI definition check: system glibc predates this version tag"
    );
    version_definition(&libc, "GLIBC_ABI_GNU2_TLS", false);
}

#[test]
fn check_dt_x86_64_plt() {
    let libc = installed_libc();
    let defs = readelf_stdout(&["-WV"], &libc);
    skip_unless!(
        defs.contains("GLIBC_ABI_DT_X86_64_PLT"),
        "skipping: x86-64 PLT ABI definition check: system glibc predates this version tag"
    );
    version_definition(&libc, "GLIBC_ABI_DT_X86_64_PLT", false);
}

#[test]
fn check_abi_ld() {
    let mut t = TestDir::new();
    let ld = runtime_loader(&mut t);
    let symbols = readelf_stdout(&["-W", "--dyn-syms"], &ld);
    for (symbol, kind) in [
        ("__libc_stack_end@@GLIBC_2.2.5", "OBJECT"),
        ("_r_debug@@GLIBC_2.2.5", "OBJECT"),
        ("_dl_mcount@@GLIBC_2.2.5", "FUNC"),
        ("__tls_get_addr@@GLIBC_2.3", "FUNC"),
    ] {
        assert!(
            symbols.lines().any(|line| {
                let fields: Vec<_> = line.split_whitespace().collect();
                fields.get(3) == Some(&kind) && fields.get(7) == Some(&symbol) && fields.get(6) != Some(&"UND")
            }),
            "{symbol} missing: {symbols}"
        );
    }
}

#[test]
fn check_rtld() {
    let mut t = TestDir::new();
    let code = t.obj(
        "loader.c",
        r#"
extern const char __ehdr_start[] __attribute__((visibility("hidden")));
extern const char _end[] __attribute__((visibility("hidden")));
const void *volatile bounds[] = {__ehdr_start, _end};
"#,
        &["-fPIC"],
    );
    let image = link(&t, "loader.so", &[&code], &["-shared", "-nostdlib"]);
    let relocations = readelf_stdout(&["-Wr"], &image);
    assert_eq!(relocations.matches("R_X86_64_RELATIVE").count(), 2, "{relocations}");
    for image in [image, runtime_loader(&mut t)] {
        let relocations = readelf_stdout(&["-Wr"], &image);
        assert!(
            !relocations.lines().any(|line| {
                line.contains("R_X86_64_64") && (line.contains("__ehdr_start") || line.contains("_end"))
            }),
            "{relocations}"
        );
    }
}

#[test]
fn check_localplt() {
    let mut t = TestDir::new();
    let caller = t.obj(
        "caller.c",
        "int local(void) __attribute__((visibility(\"hidden\")));\n\
         int external(void); int caller(void) {return local() + external();}",
        &["-fPIC"],
    );
    let callee = t.obj("local.c", "int local(void) {return 11;}", &["-fPIC"]);
    let image = link(&t, "internal.so", &[&caller, &callee], &["-shared", "-nostdlib", "-Wl,-z,lazy"]);
    let relocations = readelf_stdout(&["-Wr"], &image);
    let plt: Vec<_> = relocations.lines().filter(|entry| entry.contains("JUMP_SLOT")).collect();
    assert_eq!(plt.len(), 1, "{relocations}");
    assert!(plt[0].contains(" external "), "{relocations}");
}

#[test]
fn tst_relro_ldso() {
    let mut t = TestDir::new();
    let loader = runtime_loader(&mut t);
    let headers = readelf_stdout(&["-Wl"], &loader);
    let header: Vec<_> =
        headers.lines().find(|line| line.trim_start().starts_with("GNU_RELRO")).unwrap().split_whitespace().collect();
    let start = u64::from_str_radix(header[2].trim_start_matches("0x"), 16).unwrap();
    let size = u64::from_str_radix(header[5].trim_start_matches("0x"), 16).unwrap();
    let symbols = readelf_stdout(&["-W", "--dyn-syms"], &loader);
    let symbol: Vec<_> =
        symbols.lines().find(|line| line.contains(" _rtld_global_ro@")).unwrap().split_whitespace().collect();
    let address = u64::from_str_radix(symbol[1], 16).unwrap();
    let bytes = symbol[2].parse::<u64>().unwrap();
    assert!(address >= start && address + bytes <= start + size, "{headers}\n{symbols}");
}

#[test]
fn tst_glibcelf() {
    use bald_elf_types::{EM_X86_64, ET_DYN, SHF_ALLOC, SHF_EXECINSTR, SHT_DYNSYM, SHT_STRTAB, STB_GLOBAL, STT_FUNC};
    use bald_elf64_view::{Elf64View, SymbolTable};

    let mut t = TestDir::new();
    let path = pic_library(&mut t);
    let data = std::fs::read(path).unwrap();
    let image = Elf64View::parse(&data).expect("parse Bald ELF output");
    assert_eq!((image.machine(), image.object_type()), (EM_X86_64, ET_DYN));
    let section = |name: &[u8]| image.sections().find(|entry| image.section_name_eq(*entry, name)).unwrap();
    let text = section(b".text");
    assert_eq!(text.flags() & (SHF_ALLOC | SHF_EXECINSTR), SHF_ALLOC | SHF_EXECINSTR);
    let table = section(b".dynsym");
    assert_eq!(table.section_type(), SHT_DYNSYM);
    let strings = image.section(table.link() as usize).unwrap();
    assert_eq!(strings.section_type(), SHT_STRTAB);
    let names = &data[strings.file_range(data.len()).unwrap()];
    let symbols = SymbolTable::parse(&data, table).unwrap();
    let exported = symbols
        .globals()
        .find(|entry| names.get(entry.name_offset() as usize..).is_some_and(|rest| rest.starts_with(b"exported\0")));
    let exported = exported.expect("exported dynamic symbol");
    assert_eq!((exported.info() >> 4, exported.info() & 15), (STB_GLOBAL, STT_FUNC));
}
