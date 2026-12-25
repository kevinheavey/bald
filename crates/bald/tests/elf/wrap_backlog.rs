#![cfg(not(windows))]
use bald_test_support_base::{
    elf_core::{TestDir, output_ok},
    elf_tools::readelf_stdout,
};
use bald_test_support_elf::elf_harness::bald_ld;
use std::process::Command;
fn link(t: &TestDir, name: &str, args: &[&str], lld: bool) {
    let mut cmd = bald_ld();
    // Select the driver by argv[0].
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.arg0(if lld { "ld.lld" } else { "ld.bfd" });
    }
    output_ok(cmd.current_dir(t.dir.path()).args(args).arg("-o").arg(name), "wrap link");
}
#[test]
fn partial_wrap_keeps_synthetic_undefined() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".text\n.globl xf,caller\nxf: ret\ncaller: call xf\nret\n");
    link(&t, "partial.o", &["-r", "--wrap=xf", "m.o"], true);
    let syms = readelf_stdout(&["-sW"], &t.path("partial.o"));
    assert!(syms.lines().any(|l| l.contains("UND") && l.ends_with("__wrap_xf")), "{syms}");
    let rels = readelf_stdout(&["-rW"], &t.path("partial.o"));
    assert!(rels.contains("__wrap_xf"), "{rels}");
}
#[test]
fn forced_wrapped_demand_keeps_as_needed_library() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("w.s", ".text\n.globl __wrap_xf\n__wrap_xf: ret\n");
    link(&t, "libw.so", &["-shared", "w.o"], false);
    t.add_source("m.s", ".text\n.globl _start\n_start: call xf\nret\n");
    for lld in [false, true] {
        link(&t, "exe", &["m.o", "--wrap=xf", "-u", "__wrap_xf", "--as-needed", "./libw.so"], lld);
        let dynamic = readelf_stdout(&["-dW"], &t.path("exe"));
        assert!(dynamic.contains("libw.so"), "{dynamic}");
    }
}
#[test]
fn gnu_shared_wrap_extracts_archive_provider() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("u.s", ".text\n.globl u\nu: call xf\nret\n");
    link(&t, "libu.so", &["-shared", "u.o"], false);
    t.add_source("w.s", ".text\n.globl __wrap_xf\n__wrap_xf: ret\n");
    output_ok(Command::new("ar").current_dir(t.dir.path()).args(["crs", "libw.a", "w.o"]), "archive");
    t.add_source("m.s", ".text\n.globl _start\n_start: call u\nret\n");
    link(&t, "exe", &["m.o", "./libu.so", "libw.a", "--wrap=xf"], false);
    let syms = readelf_stdout(&["--dyn-syms", "-W"], &t.path("exe"));
    assert!(syms.lines().any(|l| !l.contains("UND") && l.ends_with("__wrap_xf")), "{syms}");
}
#[test]
fn versioned_object_exports_original_wrapped_definition() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("u.s", ".data\n.globl value\nvalue: .quad xf\n");
    link(&t, "libu.so", &["-shared", "u.o"], false);
    t.add_source("m.s", ".data\n.globl xf,__wrap_xf\nxf: .quad 10\n__wrap_xf: .quad 20\n.globl unrelated\nunrelated: .quad 1\n.symver unrelated,unrelated@V1\n.text\n.globl _start\n_start: ret\n");
    link(&t, "exe", &["m.o", "./libu.so", "--wrap=xf"], true);
    let syms = readelf_stdout(&["--dyn-syms", "-W"], &t.path("exe"));
    assert!(syms.lines().any(|l| !l.contains("UND") && l.ends_with(" xf")), "{syms}");
}
#[test]
fn lld_wrapped_original_is_not_a_dynamic_demand() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".text\n.globl call\ncall: jmp xf@PLT\n.globl __wrap_xf\n__wrap_xf: ret\n");
    t.add_source("x.s", ".text\n.globl xf\nxf: ret\n");
    link(&t, "libx.so", &["-shared", "x.o"], true);
    link(&t, "libm.so", &["-shared", "m.o", "--wrap=xf", "--as-needed", "./libx.so"], true);
    let syms = readelf_stdout(&["--dyn-syms", "-W"], &t.path("libm.so"));
    assert!(!syms.lines().any(|l| l.ends_with(" xf")), "{syms}");
    let dynamic = readelf_stdout(&["-dW"], &t.path("libm.so"));
    assert!(!dynamic.contains("NEEDED"), "{dynamic}");
}
#[test]
fn lld_wrapper_binding_uses_extracted_definition() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".data\n.weak xf\nxf: .quad 1\n.text\n.globl _start\n_start: call other\nret\n");
    t.add_source("a.s", ".data\n.globl xf\nxf: .quad 2\n.text\n.globl other\nother: ret\n");
    t.add_source("w.s", ".data\n.globl __wrap_xf\n__wrap_xf: .quad 3\n");
    output_ok(Command::new("ar").current_dir(t.dir.path()).args(["crs", "liba.a", "a.o", "w.o"]), "archive");
    link(&t, "exe", &["m.o", "liba.a", "--wrap=xf"], true);
    let syms = readelf_stdout(&["-sW"], &t.path("exe"));
    assert!(syms.lines().any(|l| !l.contains("UND") && l.ends_with(" __wrap_xf")), "{syms}");
}
#[test]
fn weak_real_reference_extracts_original_archive_member() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".data\n.weak __real_xf\n.globl probe\nprobe: .quad __real_xf\n");
    t.add_source("x.s", ".text\n.globl xf\nxf: ret\n");
    output_ok(Command::new("ar").current_dir(t.dir.path()).args(["crs", "libx.a", "x.o"]), "archive");
    link(&t, "libm.so", &["-shared", "m.o", "libx.a", "--wrap=xf"], true);
    let syms = readelf_stdout(&["--dyn-syms", "-W"], &t.path("libm.so"));
    assert!(syms.lines().any(|l| !l.contains("UND") && l.contains("WEAK") && l.ends_with(" xf")), "{syms}");
}
#[test]
fn needed_library_demands_precede_following_archive_weak_definition() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("u.s", ".data\n.globl needed\nneeded: .quad xf\n");
    link(&t, "libu.so", &["-shared", "u.o"], false);
    t.add_source("m.s", ".text\n.globl _start\n_start: ret\n.data\n.quad needed, other\n");
    t.add_source("a.s", ".data\n.globl xf, marker\nxf: .quad 2\nmarker: .quad 3\n");
    t.add_source("b.s", ".data\n.weak xf\nxf: .quad 1\n.globl other\nother: .quad 4\n");
    output_ok(Command::new("ar").current_dir(t.dir.path()).args(["crs", "liba.a", "a.o", "b.o"]), "archive");
    for group in [false, true] {
        let mut args = vec!["m.o"];
        if group {
            args.push("--start-group");
        }
        args.extend(["--as-needed", "./libu.so", "liba.a"]);
        if group {
            args.push("--end-group");
        }
        link(&t, "exe", &args, false);
        let syms = readelf_stdout(&["-sW"], &t.path("exe"));
        assert!(syms.lines().any(|l| l.ends_with(" marker")), "{syms}");
    }
}
#[test]
fn overlapping_wraps_follow_driver_precedence() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".text\n.globl _start\n_start: call __real_xf\nmov %eax,%edi\nmov $60,%eax\nsyscall\n");
    t.add_source("d.s", ".text\n.globl xf,__wrap_xf,__wrap___real_xf\nxf: mov $6,%eax\nret\n__wrap_xf: mov $100,%eax\nret\n__wrap___real_xf: mov $55,%eax\nret\n");
    for lld in [false, true] {
        for real_first in [false, true] {
            let options =
                if real_first { ["--wrap=__real_xf", "--wrap=xf"] } else { ["--wrap=xf", "--wrap=__real_xf"] };
            link(&t, "exe", &["m.o", "d.o", options[0], options[1]], lld);
            assert_eq!(
                Command::new(t.path("exe")).status().unwrap().code(),
                Some(if lld && real_first { 6 } else { 55 })
            );
        }
    }
}

#[test]
fn weak_shared_real_reference_extracts_original_member() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("u.s", ".data\n.weak __real_xf\n.globl probe\nprobe: .quad __real_xf\n");
    link(&t, "libu.so", &["-shared", "u.o"], true);
    t.add_source("x.s", ".text\n.globl xf,marker\nxf: ret\nmarker: ret\n");
    output_ok(Command::new("ar").current_dir(t.dir.path()).args(["crs", "libx.a", "x.o"]), "archive");
    link(&t, "libm.so", &["-shared", "./libu.so", "libx.a", "--wrap=xf"], true);
    let syms = readelf_stdout(&["-sW"], &t.path("libm.so"));
    assert!(syms.lines().any(|l| !l.contains("UND") && l.ends_with(" marker")), "{syms}");
}
#[test]
fn lld_extracted_weak_original_does_not_fetch_strong_wrapper() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("d.s", ".data\n.globl xf\nxf: .quad 1\n");
    link(&t, "libd.so", &["-shared", "d.o"], true);
    t.add_source("m.s", ".text\n.globl _start\n_start: call other\nret\n");
    t.add_source("a.s", ".data\n.weak xf\nxf: .quad 2\n.text\n.globl other\nother: ret\n");
    t.add_source("w.s", ".data\n.globl __wrap_xf,marker\n__wrap_xf: .quad 3\nmarker: .quad 4\n");
    output_ok(Command::new("ar").current_dir(t.dir.path()).args(["crs", "liba.a", "a.o", "w.o"]), "archive");
    link(&t, "exe", &["m.o", "liba.a", "./libd.so", "--wrap=xf"], true);
    let syms = readelf_stdout(&["-sW"], &t.path("exe"));
    assert!(!syms.lines().any(|l| l.ends_with(" marker")), "{syms}");
}

#[test]
fn lld_wrapped_provide_uses_wrapper_definition_state() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".text\n.globl _start,xf\n_start: call xf\nret\nxf: ret\n");
    t.write("s.ld", "PROVIDE(xf = 123);");
    link(&t, "out", &["--wrap=xf", "-T", "s.ld", "m.o"], true);
    let syms = readelf_stdout(&["-sW"], &t.path("out"));
    assert!(syms.lines().any(|line| line.contains("000000000000007b") && line.ends_with(" __wrap_xf")), "{syms}");
}

#[test]
fn lld_default_version_definition_blocks_provide() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".text\n.globl _start,impl\n_start: ret\nimpl: ret\n.symver impl,xf@@V\n.data\n.quad xf\n");
    t.write("s.ld", "PROVIDE(xf = 123);");
    t.write("v.map", "V { global: xf; };");
    for args in [vec!["-T", "s.ld", "m.o"], vec!["-shared", "--version-script=v.map", "-T", "s.ld", "m.o"]] {
        link(&t, "out", &args, true);
        let syms = readelf_stdout(&["-sW"], &t.path("out"));
        assert!(!syms.lines().any(|line| line.contains("000000000000007b") && line.ends_with(" xf")), "{syms}");
    }
}

#[test]
fn lld_extracted_default_version_blocks_provide() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("m.s", ".text\n.globl _start\n_start: call needed\nret\n.data\n.quad xf\n");
    let member = t.add_source("v.s", ".text\n.globl needed,impl\nneeded: ret\nimpl: ret\n.symver impl,xf@@V\n");
    t.archive("libv.a", &[&member], "crs");
    t.write("s.ld", "PROVIDE(xf = 123);");
    link(&t, "out", &["-T", "s.ld", "m.o", "libv.a"], true);
    let syms = readelf_stdout(&["-sW"], &t.path("out"));
    assert!(!syms.lines().any(|line| line.contains("000000000000007b") && line.ends_with(" xf")), "{syms}");
}

#[test]
fn shared_symver_own_node_matches_only_base() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("v.s", ".text\n.globl impl,plain\nimpl: ret\nplain: ret\n.symver impl,api@V\n");
    for lld in [false, true] {
        for (pattern, exported) in [("\"api@V\"", false), ("api", true)] {
            t.write("v.map", format!("V {{ global: {pattern}; plain; local: *; }};"));
            link(&t, "out.so", &["-shared", "--version-script=v.map", "v.o"], lld);
            let syms = readelf_stdout(&["--dyn-syms", "-W"], &t.path("out.so"));
            assert_eq!(syms.lines().any(|line| line.ends_with(" api@V")), exported, "{lld} {pattern}: {syms}");
        }
    }
}

#[test]
fn gnu_wraps_shared_references_once_even_when_needed_search_reuses_a_library() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("leaf.s", ".text\n.globl leaf\nleaf: jmp target@PLT\n");
    t.add_source("mid.s", ".text\n.globl mid\nmid: jmp leaf@PLT\n");
    t.add_source(
        "main.s",
        ".text\n.globl _start,__wrap_target,__wrap___wrap_target\n_start: call mid; ret\n\
         __wrap_target: ret\n__wrap___wrap_target: ret\n",
    );
    link(&t, "libleaf.so", &["-shared", "-soname", "libleaf.so", "leaf.o"], false);
    link(&t, "libmid.so", &["-shared", "mid.o", "./libleaf.so"], false);
    for (libraries, direct) in [
        (&["./libmid.so", "./libleaf.so"][..], true),
        (&["./libmid.so"], false),
        (&["--as-needed", "./libleaf.so", "--no-as-needed", "./libmid.so"], false),
    ] {
        let mut args = vec!["main.o", "--wrap=target", "--wrap=__wrap_target", "-rpath-link", "."];
        args.extend_from_slice(libraries);
        link(&t, "exe", &args, false);
        let dynamic = readelf_stdout(&["-dW"], &t.path("exe"));
        assert_eq!(dynamic.contains("libleaf.so"), direct, "{args:?} {dynamic}");
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("exe"));
        assert!(symbols.lines().any(|line| line.ends_with(" __wrap_target")), "{args:?} {symbols}");
        assert!(!symbols.contains("__wrap___wrap_target"), "{args:?} {symbols}");
    }
}

#[test]
fn gnu_wrap_preserves_versioned_shared_library_references() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("provider.s", ".text\n.globl target\ntarget: ret\n");
    t.write("v.ld", "V1 { global: target; local: *; };\n");
    link(&t, "libv.so", &["-shared", "-soname", "libv.so", "--version-script=v.ld", "provider.o"], false);
    t.add_source("leaf.s", ".text\n.globl leaf\nleaf: jmp target@PLT\n");
    link(&t, "libleaf.so", &["-shared", "leaf.o", "./libv.so"], false);
    let imports = readelf_stdout(&["--dyn-syms", "-W"], &t.path("libleaf.so"));
    assert!(imports.contains("target@V1"), "{imports}");
    t.add_source("main.s", ".text\n.globl _start,__wrap_target\n_start: call leaf; ret\n__wrap_target: ret\n");
    link(&t, "exe", &["main.o", "--wrap=target", "--wrap=target@V1", "-rpath-link", ".", "./libleaf.so"], false);
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("exe"));
    assert!(!symbols.contains("__wrap_target"), "{symbols}");
}
/// `m.o` defines `xf` and `__real_xf` and reads the latter: `xf` (1) for ld.lld, its own (2) for GNU ld.
#[test]
fn a_file_that_defines_the_real_name_reads_the_original_in_lld_mode() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "m.s",
        ".text\n.globl _start\n_start: movq seen,%rax\nmovl (%rax),%edi\nmovl $60,%eax\nsyscall\n\
         .data\n.globl xf\nxf: .long 1\n.globl __real_xf\n__real_xf: .long 2\n.balign 8\nseen: .quad __real_xf\n",
    );
    t.add_source("w.s", ".data\n.globl __wrap_xf\n__wrap_xf: .long 3\n");
    for (lld, wrap, code) in [(true, true, 1), (false, true, 2), (true, false, 2)] {
        let args: &[&str] = if wrap { &["m.o", "w.o", "--wrap=xf"] } else { &["m.o", "w.o"] };
        link(&t, "exe", args, lld);
        assert_eq!(Command::new(t.path("exe")).status().unwrap().code(), Some(code), "lld={lld}, wrap={wrap}");
    }
}

/// `__wrap_n0` is as strong as `n0` for ld.lld, also if `n0` is COMMON storage that nothing uses. The library goes on exporting `n0`.
#[test]
fn an_unused_common_makes_its_wrapper_strong_in_lld_mode() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("strong.s", ".comm n0,8,8\n");
    t.add_source("weak_use.s", ".weak n0\n.data\n.quad n0\n");
    for args in [&["strong.o"][..], &["weak_use.o", "strong.o"]] {
        link(&t, "lib.so", &[args, &["-shared", "--wrap=n0"]].concat(), true);
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("lib.so"));
        let row = |name: &str| {
            symbols
                .lines()
                .map(|line| line.split_whitespace().collect::<Vec<_>>())
                .find(|row| row.last() == Some(&name))
        };
        let wrapper = row("__wrap_n0").unwrap_or_else(|| panic!("{args:?}: {symbols}"));
        assert_eq!((wrapper[4], wrapper[6]), ("GLOBAL", "UND"), "{args:?}: {symbols}");
        assert_ne!(row("n0").unwrap_or_else(|| panic!("{args:?}: {symbols}"))[6], "UND", "{args:?}: {symbols}");
    }
}
