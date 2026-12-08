//! Dynamic linking: DT_NEEDED and --as-needed, dynamic tags, plus
//! whole-link robustness (file descriptors, the LTO plugin).

use super::*;

/// Gold PR 10708: linking QtWebKit (1600+ objects) with `ulimit -n 1024`
/// failed with "out of file descriptors and couldn't close any". A link
/// with far more inputs than the descriptor limit must still succeed.
#[test]
fn pr_10708_many_inputs_link_under_low_descriptor_limit() {
    let Some(f) = Fixture::native(&["as", "sh"]) else { return };
    f.asm("start", "\t.globl _start\n_start:\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n");
    let piece = f.asm("piece", "\t.data\n\t.long 1\n\t.text\n\tnop\n");
    let mut args = vec![f.bald("ld.gold").display().to_string(), "start.o".to_string()];
    for index in 0..300 {
        let name = format!("p{index}.o");
        std::fs::copy(&piece, f.path(&name)).unwrap();
        args.push(name);
    }
    args.extend(["-o".to_string(), "out".to_string()]);
    let out = f.command("sh").arg("-c").arg("ulimit -n 32 && exec \"$@\"").arg("sh").args(&args).output().unwrap();
    assert!(out.status.success(), "300 inputs with ulimit -n 32:\n{}", stderr(&out));
    assert_eq!(f.exec("out").status.code(), Some(0));
}

/// Gold PR 10842: with GCC's LTO plugin, `-fwhole-program` and
/// `--gc-sections`, gold crashed on the plugin's placeholder SHN_ABS
/// symbols for code LTO dropped (32-bit only). The program must link and
/// run, natively and with `-m32` when a 32-bit toolchain is installed.
#[test]
fn pr_10842_lto_plugin_whole_program_gc_sections_links() {
    let Some(f) = Fixture::native(&["gcc", "ar"]) else { return };
    let sources = [
        ("foo.c", "extern int bar(int);\nint baz;\nint foo(int i) { baz = i; return bar(i); }\n"),
        (
            "bar.c",
            "const int something[] = { 2, 6, 8, 12, 36, 42, 50, 56 };\nextern int baz;\n\
             int bar(int i) { return baz + something[i & 7]; }\n",
        ),
        ("main.c", "extern int foo(int);\nint main(int argc, char **argv) { return foo(argc - 1); }\n"),
    ];
    let flags = ["-O3", "-flto", "-ffunction-sections", "-fdata-sections"];
    let has_m32 = f
        .command("gcc")
        .args(["-m32", "-print-file-name=crt1.o"])
        .output()
        .is_ok_and(|out| out.status.success() && stdout(&out).trim().starts_with('/'));
    let mut modes = vec![""];
    if has_m32 {
        modes.push("-m32");
    } else {
        eprintln!("skipping -m32: no 32-bit crt1.o");
    }
    for mode in modes {
        let suffix = if mode.is_empty() { "64" } else { "32" };
        let mut objects = Vec::new();
        for (file, text) in sources {
            let name = format!("{suffix}_{file}");
            let mut cflags: Vec<&str> = flags.to_vec();
            if !mode.is_empty() {
                cflags.push(mode);
            }
            objects.push(f.cc("gcc", &name, text, &cflags));
        }
        let archive = f.archive(&format!("libfoobar{suffix}.a"), &[&objects[0], &objects[1]]);
        let exe = format!("prog{suffix}");
        let mut args: Vec<String> = flags.iter().map(|s| s.to_string()).collect();
        if !mode.is_empty() {
            args.push(mode.to_string());
        }
        args.extend(["-fwhole-program", "-fuse-linker-plugin", "-Wl,--gc-sections"].map(String::from));
        args.push(objects[2].display().to_string());
        args.push(archive.display().to_string());
        args.extend(["-o".to_string(), exe.clone()]);
        f.driver_link_ok("gcc", &args);
        assert_eq!(f.exec(&exe).status.code(), Some(2), "{exe}");
    }
}

/// Gold PR 10880 (and 10875): `--as-needed` had no effect, so every listed
/// shared library got a DT_NEEDED. A library nothing refers to must be
/// left out.
#[test]
fn pr_10880_as_needed_drops_unreferenced_library() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "u.c", "int unused_fn(void) { return 1; }\n", &["-fPIC"]);
    f.cc("gcc", "v.c", "int used_fn(void) { return 2; }\n", &["-fPIC"]);
    f.cc("gcc", "m.c", "extern int used_fn(void);\nint main(void) { return used_fn(); }\n", &[]);
    f.driver_link_ok("gcc", &["-shared", "u.o", "-o", "libu.so"]);
    f.driver_link_ok("gcc", &["-shared", "v.o", "-o", "libv.so"]);
    f.driver_link_ok("gcc", &["m.o", "-Wl,--as-needed", "-L.", "-lu", "-lv", "-o", "m"]);
    let dynamic = f.readelf(&["-d"], "m");
    assert!(!dynamic.contains("[libu.so]"), "unreferenced libu.so kept:\n{dynamic}");
    assert!(dynamic.contains("[libv.so]"), "{dynamic}");
    assert_eq!(f.exec("m").status.code(), Some(2));
}

/// Gold PR 11042: after the PR 10880 fix, `--as-needed` dropped a library
/// whose only use was a variable reached through a copy relocation
/// (`gtk_minor_version`), and the program failed with "symbol lookup
/// error". Such a library is needed.
#[test]
fn pr_11042_as_needed_keeps_library_used_through_copy_reloc() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "v.c", "int gtk_minor_version = 18;\n", &["-fPIC"]);
    f.cc("gcc", "m.c", "extern int gtk_minor_version;\nint main(void) { return gtk_minor_version; }\n", &["-fno-pic"]);
    f.driver_link_ok("gcc", &["-shared", "v.o", "-o", "libgtk.so"]);
    f.driver_link_ok("gcc", &["-no-pie", "-Wl,--as-needed", "m.o", "-L.", "-lgtk", "-o", "m"]);
    assert!(f.readelf(&["-r"], "m").contains("R_X86_64_COPY"), "the test needs a copy relocation");
    let dynamic = f.readelf(&["-d"], "m");
    assert!(dynamic.contains("[libgtk.so]"), "library supplying a copy-relocated variable dropped:\n{dynamic}");
    let run = f.exec("m");
    assert_eq!(run.status.code(), Some(18), "{}", stderr(&run));
}

/// Gold PR 11061: gold emitted no DT_RELACOUNT. It must be present and
/// count the R_X86_64_RELATIVE relocations, which lead `.rela.dyn`.
#[test]
fn pr_11061_relacount_counts_leading_relative_relocs() {
    let Some(f) = Fixture::new(&["as", "readelf"]) else { return };
    f.asm(
        "l",
        "\t.text\n\t.globl get\nget:\n\tmovq ext@GOTPCREL(%rip), %rax\n\tret\n\
         \t.data\nloc_a:\n\t.long 1\nloc_b:\n\t.long 2\n\t.globl ptrs\nptrs:\n\
         \t.quad loc_a\n\t.quad loc_b\n\t.quad loc_a + 4\n\t.quad ext\n",
    );
    f.gold_ok(&["-shared", "l.o", "-o", "l.so"]);
    let dynamic = f.readelf(&["-d"], "l.so");
    let count: usize = dynamic
        .lines()
        .find(|line| line.contains("(RELACOUNT)"))
        .unwrap_or_else(|| panic!("no DT_RELACOUNT:\n{dynamic}"))
        .split_whitespace()
        .last()
        .unwrap()
        .parse()
        .unwrap();
    let relocs = f.readelf(&["-r"], "l.so");
    let dyn_relocs: Vec<&str> = relocs
        .split("'.rela.dyn'")
        .nth(1)
        .expect(".rela.dyn")
        .lines()
        .skip(2)
        .take_while(|line| !line.trim().is_empty())
        .collect();
    let relative = dyn_relocs.iter().filter(|line| line.contains("R_X86_64_RELATIVE")).count();
    let leading = dyn_relocs.iter().take_while(|line| line.contains("R_X86_64_RELATIVE")).count();
    assert!(relative >= 3, "{relocs}");
    assert_eq!((count, leading), (relative, relative), "{dynamic}\n{relocs}");
}
