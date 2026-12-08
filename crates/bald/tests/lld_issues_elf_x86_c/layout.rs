use super::*;
use std::os::unix::process::ExitStatusExt;

/// LLD #142927: with no PHDRS command, a script that assigns `.text` to the
/// program header `:C` linked silently; GNU ld reports the non-existent
/// phdr.
#[test]
#[ignore = "Bald shares LLD #142927: a section assigned to a non-existent phdr links without a diagnostic"]
fn lld_142927_section_assigned_to_undefined_phdr_is_an_error() {
    if !host_has(&["cc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "1.c", "int foo() { return 1; }\nint var = 3;\n");
    tool(&t, "cc", &["-c", "-ffunction-sections", "-fdata-sections", "1.c", "-o", "1.o"]);
    write(&t, "script.t", "SECTIONS {\n  .text : { *(.text.*) } :C\n  .data : { *(.data.*) }\n}\n");
    let out = link(&t, &["-T", "script.t", "1.o", "-o", "1.out"]);
    assert_diagnosed(&out, &["C"]);
}

/// LLD #234724: an ONLY_IF_RO output section with a symbol-based address
/// whose constraint fails, followed by a symbol assignment, crashed ld.lld
/// in compareSections. GNU ld links it, `.data` becoming an orphan.
#[test]
fn lld_234724_failed_only_if_ro_with_symbol_address_links() {
    if !host_has(&["llvm-mc", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    let object = mc(&t, "a", ".globl _start\n_start:\n  ret\n.data\n.long 1\n");
    write(&t, "t.lds", "f = 0x1000;\nSECTIONS { .foo f : ONLY_IF_RO { *(.data) } }\ns = 2;\n");
    link_ok(&t, &["-T", "t.lds", &object, "-o", "a.out"]);
    let headers = readelf(&t, &["-SW"], "a.out");
    assert!(headers.contains(" .data ") && !headers.contains(".foo"), "{headers}");
}

/// LLD #248603: with `-n`, ld.lld put an R E and an RW PT_LOAD in the same
/// page, so mapping the data removed execute permission from the entry
/// point and the program died with SIGSEGV before running.
#[test]
#[ignore = "Bald shares LLD #248603: -n puts R E and RW PT_LOADs in one page; the program faults before _start"]
fn lld_248603_nmagic_program_reaches_its_entry_point() {
    if !host_has(&["cc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "start.c",
        "volatile int data = 1;\n__attribute__((noreturn)) void _start(void) {\n  data++;\n  __builtin_trap();\n}\n",
    );
    tool(&t, "cc", &["-O0", "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-c", "start.c", "-o", "start.o"]);
    for flags in [&[][..], &["-n"][..]] {
        let mut args = vec!["-m", "elf_x86_64", "-static", "-e", "_start"];
        args.extend_from_slice(flags);
        args.extend_from_slice(&["start.o", "-o", "nmagic"]);
        link_ok(&t, &args);
        let status = Command::new(t.path("nmagic")).status().unwrap();
        // The program traps (SIGILL) once it reaches `_start`.
        assert_eq!(status.signal(), Some(4), "{flags:?}: {status:?}\n{}", readelf(&t, &["-lW"], "nmagic"));
    }
}

/// LLD #168720: ld.lld leaves `sh_entsize` 0 for `.plt` (and `.plt.sec`),
/// where GNU ld records the 16-byte entry size.
#[test]
#[ignore = "Bald shares LLD #168720: ld.lld output records sh_entsize 0 for .plt"]
fn lld_168720_plt_records_its_entry_size() {
    if !host_has(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    let lib = mc(&t, "lib", ".globl f\n.type f,@function\nf: ret\n");
    link_ok(&t, &["-shared", "-soname", "libf.so", &lib, "-o", "libf.so"]);
    let main = mc(&t, "m", ".globl _start\n_start:\n  call f@PLT\n  ret\n");
    for extra in [&[][..], &["-z", "ibtplt"][..]] {
        let mut args = vec!["-pie", "-z", "lazy"];
        args.extend_from_slice(extra);
        args.extend_from_slice(&[&main, "libf.so", "-o", "out"]);
        link_ok(&t, &args);
        let (_, list) = sections(&t.path("out"));
        let plts: Vec<_> = list.iter().filter(|s| s.name == ".plt" || s.name == ".plt.sec").collect();
        assert!(!plts.is_empty(), "{extra:?}: no .plt");
        for plt in plts {
            assert_eq!(plt.entsize, 16, "{extra:?}: {} sh_entsize", plt.name);
        }
    }
}

/// LLD #207459: `--mmap-output-file` should write the output through a file
/// mapping, so a large output does not need anonymous memory. Under
/// `ulimit -d`, LLD 21 failed with that flag ("Cannot allocate memory") and
/// only succeeded with `--no-mmap-output-file`.
#[test]
#[ignore = "Bald shares LLD #207459: with --mmap-output-file a large output still needs anonymous memory (Bald dies with SIGSEGV under ulimit -d)"]
fn lld_207459_mmap_output_file_needs_no_anonymous_memory_for_the_output() {
    if !host_has(&["cc"]) {
        return;
    }
    let t = TestDir::new();
    tool(&t, "cc", &["-xc", "-c", "-o", "empty.o", "/dev/null"]);
    let limited = |args: &[&str]| {
        Command::new("sh")
            .arg("-c")
            .arg("ulimit -d 262144 && exec \"$0\" \"$@\"")
            .arg(lld(&t))
            .args(args)
            .current_dir(t.dir.path())
            .output()
            .unwrap()
    };
    let baseline = limited(&["-shared", "-o", "small.so", "empty.o", "--mmap-output-file"]);
    if !baseline.status.success() {
        eprintln!("skipping: even an empty link needs more than 256 MiB of data:\n{}", stderr(&baseline));
        return;
    }
    // A 384 MiB (sparse) blob: more than the data limit.
    std::fs::File::create(t.path("blob")).unwrap().set_len(384 << 20).unwrap();
    let out = limited(&[
        "-shared",
        "-o",
        "out.so",
        "empty.o",
        "--format=binary",
        "blob",
        "--format=elf",
        "--threads=1",
        "--mmap-output-file",
    ]);
    assert!(out.status.success(), "{:?}:\n{}", out.status, stderr(&out));
    assert!(std::fs::metadata(t.path("out.so")).unwrap().len() > 384 << 20);
}

/// LLD #120192: with `--emit-relocs`/`-q`, ld.lld wrote the two `.symver`
/// definitions `numa_max_possible_node@libnuma_1.1` and `@@libnuma_1.2` to
/// `.symtab` as two global symbols both named `numa_max_possible_node`
/// (BOLT rejects that); GNU ld keeps the version in the names.
#[test]
#[ignore = "Bald shares LLD #120192: -q output has two global .symtab symbols with the same unversioned name"]
fn lld_120192_versioned_definitions_keep_unique_global_symtab_names() {
    if !host_has(&["cc", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "test.c",
        "#define SYMVER(a,b) __asm__ (\".symver \" a \",\" b);\nstatic int nodemask_sz = 0;\n\
         SYMVER(\"numa_max_possible_node_v1\", \"numa_max_possible_node@libnuma_1.1\")\n\
         int numa_max_possible_node_v1(void) { return 63; }\n\
         SYMVER(\"numa_max_possible_node_v2\", \"numa_max_possible_node@@libnuma_1.2\")\n\
         int numa_max_possible_node_v2(void) { return nodemask_sz; }\n",
    );
    write(&t, "main.c", "int numa_max_possible_node(void);\nint main() { return numa_max_possible_node(); }\n");
    tool(&t, "cc", &["-c", "test.c", "-o", "test.o"]);
    tool(&t, "cc", &["-c", "main.c", "-o", "main.o"]);
    link_ok(&t, &["-q", "-e", "main", "test.o", "main.o", "-o", "a.out"]);
    let symbols = readelf(&t, &["-sW"], "a.out");
    let symtab = symbols.split("'.symtab'").nth(1).expect("a .symtab");
    let mut globals: Vec<&str> = symtab
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() == 8 && fields[4] != "LOCAL" && fields[6] != "UND").then(|| fields[7])
        })
        .collect();
    globals.sort_unstable();
    let duplicates: Vec<_> = globals.windows(2).filter(|w| w[0] == w[1]).map(|w| w[0]).collect();
    assert!(duplicates.is_empty(), "duplicate global names {duplicates:?}:\n{symtab}");
}

/// LLD #191478: when a version script localizes globals of an `ld -r`
/// combined object, ld.lld lists them after that object's last STT_FILE, so
/// `foo_localized` from foo.c appears to come from bar.c. GNU ld puts them
/// behind a synthetic empty FILE entry.
#[test]
#[ignore = "Bald shares LLD #191478: localized symbols follow the last STT_FILE of the -r input and look like they come from bar.c"]
fn lld_191478_localized_symbols_are_not_attributed_to_another_file() {
    if !host_has(&["cc", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    for name in ["foo", "bar"] {
        write(
            &t,
            &format!("{name}.c"),
            &format!(
                "static void {name}_originally_local(void) {{}}\nvoid {name}_localized(void) {{ \
                 {name}_originally_local(); }}\nvoid {name}_exported(void) {{}}\n"
            ),
        );
        tool(&t, "cc", &["-fPIC", "-c", &format!("{name}.c"), "-o", &format!("{name}.o")]);
    }
    write(&t, "my.ldvs", "my {\n  global:\n    *_exported;\n  local: *;\n};\n");
    link_ok(&t, &["-r", "foo.o", "bar.o", "-o", "foobar.o"]);
    link_ok(&t, &["-shared", "--version-script=my.ldvs", "foobar.o", "-o", "libfoobar.so"]);
    let symbols = readelf(&t, &["-sW"], "libfoobar.so");
    let symtab = symbols.split("'.symtab'").nth(1).expect("a .symtab");
    let mut file = String::new();
    let mut seen = 0;
    for line in symtab.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() < 7 {
            continue;
        }
        let name = fields.get(7).copied().unwrap_or("");
        if fields[3] == "FILE" {
            file = name.to_owned();
        } else if let Some(source) = name.strip_suffix("_localized") {
            seen += 1;
            let wrong = if source == "foo" { "bar.c" } else { "foo.c" };
            assert_ne!(file, wrong, "{name} is listed under FILE {file}:\n{symtab}");
        }
    }
    assert_eq!(seen, 2, "{symtab}");
}
