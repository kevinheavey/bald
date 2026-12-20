#![cfg(target_os = "linux")]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, uncached_in, write_fixture};
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const GNU_LD_244: &str = "/opt/bald-test/binutils-2.44/bin/ld";

fn x86_64_tools() -> bool {
    let ok = cfg!(target_arch = "x86_64") && ["gcc", "readelf"].iter().all(|t| available(t));
    if !ok {
        eprintln!("skipping: needs an x86-64 host with gcc and readelf");
    }
    ok
}

/// A directory holding `linker` as `ld`, for `gcc -B`.
fn driver_dir(t: &TestDir, name: &str, linker: &Path) -> PathBuf {
    let dir = t.path(name);
    if !dir.exists() {
        std::fs::create_dir(&dir).unwrap();
        bald_test_support_lld::stage_elf_linker(linker, dir.join("ld")).expect("symlink linker");
    }
    dir
}

fn gcc_with(t: &TestDir, dir: &Path, args: &[&str]) -> Output {
    uncached_in("gcc", t.path("")).arg(format!("-B{}/", dir.display())).args(args).output().expect("run gcc")
}

fn readelf(args: &[&str], image: &Path) -> String {
    let out = Command::new("readelf").args(args).arg(image).output().expect("run readelf");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn hex(s: &str) -> u64 {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap()
}

/// `(address, size)` of the named section, if the image has one.
fn section(image: &Path, name: &str) -> Option<(u64, u64)> {
    readelf(&["-SW"], image).lines().find_map(|line| {
        let rest = line.trim_start().strip_prefix('[')?.split_once(']')?.1;
        let fields: Vec<&str> = rest.split_whitespace().collect();
        (fields.first() == Some(&name)).then(|| (hex(fields[2]), hex(fields[4])))
    })
}

fn dynamic_tag(image: &Path, tag: &str) -> u64 {
    let out = readelf(&["-dW"], image);
    let line = out
        .lines()
        .find(|l| l.contains(&format!("({tag})")))
        .unwrap_or_else(|| panic!("no DT_{tag} in {}:\n{out}", image.display()));
    let value = line.split(')').nth(1).unwrap().split_whitespace().next().unwrap();
    if value.starts_with("0x") { hex(value) } else { value.parse().unwrap() }
}

#[test]
fn syslinux_loaders_see_the_plt_relocation_address_last() {
    let dir = tempfile::tempdir().unwrap();
    let source =
        ".text\n.globl boot\nboot: call get_derivative_info@PLT\nret\n.section .note.GNU-stack,\"\",@progbits\n";
    for (triple, emulation, name, form) in
        [("i386-linux-gnu", "elf_i386", ".rel.plt", "REL"), ("x86_64-linux-gnu", "elf_x86_64", ".rela.plt", "RELA")]
    {
        let obj = llvm_mc_file(dir.path(), triple, &[], emulation, source);
        for flavor in ["ld.bfd", "ld.lld"] {
            let image = dir.path().join(format!("{emulation}-{flavor}.so"));
            bald_ld()
                .args(["-flavor", flavor, "-m", emulation, "-shared", "-z", "notext", "--hash-style=gnu", "-o"])
                .arg(&image)
                .arg(&obj)
                .checked_output();
            let tags = readelf(&["-dW"], &image);
            let kind = tags.lines().find(|line| line.contains("(PLTREL)")).unwrap();
            assert_eq!(kind.split_whitespace().last(), Some(form));
            // Syslinux stores both values in the same pointer while scanning .dynamic.
            assert!(tags.find("(PLTREL)").unwrap() < tags.find("(JMPREL)").unwrap(), "{flavor} {triple}:\n{tags}");
            assert_eq!(section(&image, name), Some((dynamic_tag(&image, "JMPREL"), dynamic_tag(&image, "PLTRELSZ"))));
        }
    }
}

#[test]
fn gnu_symbolic_x86_64_words_and_got_entries_start_at_zero() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf", "llvm-objcopy"], true) else { return };
    for (target, emulation) in [("x86_64-linux-gnu", "elf_x86_64"), ("x86_64-linux-gnux32", "elf32_x86_64")] {
        let obj = t.obj_for(
            "pointers",
            target,
            &[],
            r#"
            .text
            movq public@GOTPCREL(%rip), %rax
            .data
            .globl public
            .type public,@object
            public: .quad 42
            .quad public, public + 7, public - 4, imported + 8, imported - 4
            .quad local + 7
            local: .quad 3
            "#,
        );
        let args = ["-m", emulation, "-shared", "--no-relax", &obj];
        for ld in [gnu_ld(), t.bald("ld.bfd")] {
            t.link_ok(&ld, &args);
            let data = t.dump(".data");
            assert_eq!(data[8..48], [0; 40]);
            assert_eq!(data[48..56], (t.symbol_value("local") + 7).to_le_bytes());
            assert_eq!(t.dump(".got"), [0; 8]);
            let relocs = t.readelf("-rW");
            for name in ["public + 7", "public - 4", "imported + 8", "imported - 4"] {
                assert!(relocs.lines().any(|r| r.contains("R_X86_64_64") && r.ends_with(name)), "{relocs}");
            }
        }
        t.link_ok(&t.bald("ld.bfd"), &[&args[..], &["--no-apply-dynamic-relocs"]].concat());
        assert_eq!(t.dump(".data")[8..56], [0; 48]);
        t.link_ok(&t.bald("ld.lld"), &[&args[..], &["--apply-dynamic-relocs"]].concat());
        assert_eq!(t.dump(".data")[24..32], (-4_i64).to_le_bytes());
    }
}

#[test]
fn gnu_nocombreloc_keeps_scripted_got_relocations_ahead_of_orphan_data() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let obj = t.obj(
        "efi",
        r#"
        .text
        .globl _start
        _start: movq hidden@GOTPCREL(%rip), %rax
        ret
        .data
        .hidden hidden
        .globl hidden
        hidden: .quad _start
        .section .data.rel.ro,"aw",@progbits
        .quad hidden
        "#,
    );
    t.write(
        "efi.ld",
        r#"
        SECTIONS {
          . = SIZEOF_HEADERS;
          .text : { *(.text*) }
          .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) }
          .got : { got_start = .; *(.got.plt) *(.got) got_end = .; }
          .dynamic : { *(.dynamic) }
          .data : { *(.data*) }
        }
        "#,
    );
    for ld in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&ld, &["-pie", "-Bsymbolic", "-E", "--no-relax", "-z", "nocombreloc", "-T", "efi.ld", &obj]);
        let got = t.symbol_value("got_start")..t.symbol_value("got_end");
        let relocs = t.readelf("-rW");
        let places: Vec<_> = relocs
            .lines()
            .filter(|r| r.contains("R_X86_64_RELATIVE"))
            .map(|r| hex(r.split_whitespace().next().unwrap()))
            .collect();
        assert_eq!(places.len(), 3, "{relocs}");
        assert!(got.contains(&places[0]), "{got:x?}\n{relocs}");
        assert!(places[1..].iter().all(|p| !got.contains(p)), "{relocs}");
    }
}

/// Fedora's package-notes linker script (redhat-rpm-config, passed to every
/// package link as `-Wl,-dT,<script>` before binutils had
/// `--package-metadata`): one INSERT fragment adding `.note.package`.
const PACKAGE_NOTES: &str = r#"SECTIONS
{
    .note.package (READONLY) : ALIGN(4) {
        BYTE(0x04) BYTE(0x00) BYTE(0x00) BYTE(0x00) /* Length of Owner including NUL */
        BYTE(0x10) BYTE(0x00) BYTE(0x00) BYTE(0x00) /* Length of Value including NUL */
        BYTE(0x7e) BYTE(0x1a) BYTE(0xfe) BYTE(0xca) /* Note ID */
        BYTE(0x46) BYTE(0x44) BYTE(0x4f) BYTE(0x00) /* Owner: 'FDO\x00' */
        BYTE(0x7b) BYTE(0x22) BYTE(0x74) BYTE(0x79) /* Value: '{"ty' */
        BYTE(0x70) BYTE(0x65) BYTE(0x22) BYTE(0x3a) /* 'pe":' */
        BYTE(0x22) BYTE(0x72) BYTE(0x70) BYTE(0x6d) /* '"rpm' */
        BYTE(0x22) BYTE(0x7d) BYTE(0x00) BYTE(0x00) /* '"}\x00\x00' */
    }
}
INSERT AFTER .note.gnu.build-id;
"#;

/// GNU ld 2.44 keeps the default script's separate `.rela.plt` output
/// section when an INSERT script is added: the JUMP_SLOT relocations sit in
/// a `.rela.plt` section (SHF_INFO_LINK to `.got.plt`) that starts at
/// DT_JMPREL and spans DT_PLTRELSZ, and `.rela.dyn` spans DT_RELASZ. Tools
/// that find the PLT relocations by section then misname every PLT stub:
/// llvm-objdump (LLVM 18 and 23) prints `call <.plt+0x10>` and no
/// `<printf@plt>` labels, perf's PLT symbol synthesis (which looks up
/// `.rela.plt` by name) finds nothing, and LLDB places every PLT trampoline
/// symbol (`printf`, `__cxa_finalize`) at the same wrong address, so
/// stepping into or breaking on PLT stubs fails.
#[test]
fn gnu_insert_script_keeps_a_separate_rela_plt_section() {
    let Some(t) = x86_64_tools().then(TestDir::new) else { return };
    std::fs::write(t.path("notes.ld"), PACKAGE_NOTES).unwrap();
    write_fixture(t.path("main.c"), "#include <stdio.h>\nint main(void) { printf(\"%d\\n\", 4); return 0; }\n");
    write_fixture(t.path("lib.c"), "int printf(const char *, ...);\nint lf(void) { return printf(\"x\"); }\n");
    let bald = driver_dir(&t, "bald-bin", &bald_bfd_executable());
    let gnu = Path::new(GNU_LD_244).exists().then(|| driver_dir(&t, "gnu-bin", Path::new(GNU_LD_244)));

    let mut bad = Vec::new();
    for (kind, args) in [
        ("pie", &["-fcf-protection=none", "main.c"][..]),
        ("no-pie", &["-fcf-protection=none", "-no-pie", "main.c"][..]),
        ("shared", &["-fcf-protection=none", "-shared", "-fPIC", "lib.c"][..]),
    ] {
        let mut linkers = vec![("bald", &bald)];
        if let Some(gnu) = &gnu {
            linkers.push(("gnu", gnu));
        }
        for (linker, dir) in linkers {
            let out_name = format!("{kind}.{linker}");
            let mut full: Vec<&str> = args.to_vec();
            full.extend(["-Wl,-dT,notes.ld", "-o", &out_name]);
            let out = gcc_with(&t, dir, &full);
            assert!(out.status.success(), "{linker} {kind}: {}", String::from_utf8_lossy(&out.stderr));
            let image = t.path(&out_name);
            if kind != "shared" {
                let run = Command::new(&image).output().expect("run program");
                assert_eq!(String::from_utf8_lossy(&run.stdout), "4\n", "{linker} {kind}");
            }
            let jmprel = dynamic_tag(&image, "JMPREL");
            let pltrelsz = dynamic_tag(&image, "PLTRELSZ");
            let relasz = dynamic_tag(&image, "RELASZ");
            let rela_plt = section(&image, ".rela.plt");
            let rela_dyn = section(&image, ".rela.dyn");
            if rela_plt != Some((jmprel, pltrelsz)) || rela_dyn.map(|(_, size)| size) != Some(relasz) {
                bad.push(format!(
                    "{linker} {kind}: DT_JMPREL {jmprel:#x}/DT_PLTRELSZ {pltrelsz:#x}, DT_RELASZ {relasz:#x}; \
                     .rela.plt {rela_plt:x?}, .rela.dyn {rela_dyn:x?}"
                ));
            }
            if kind == "pie" && available("llvm-objdump") {
                let dis = Command::new("llvm-objdump").arg("-d").arg(&image).output().expect("run llvm-objdump");
                if !String::from_utf8_lossy(&dis.stdout).contains("<printf@plt>:") {
                    bad.push(format!("{linker} {kind}: llvm-objdump names no <printf@plt> stub"));
                }
            }
        }
    }
    assert!(
        bad.is_empty(),
        "GNU ld 2.44 keeps .rela.plt (= DT_JMPREL/DT_PLTRELSZ) separate from .rela.dyn under an INSERT script:\n{}",
        bad.join("\n")
    );
}

/// GNU ld 2.44 links any number of input sections with an INSERT script
/// added to the default script, as it does without one. Without the script,
/// or with a full `-T` copy of the default script, the same inputs link.
#[test]
fn gnu_insert_script_links_more_than_8192_input_sections() {
    let Some(t) = x86_64_tools().then(TestDir::new) else { return };
    write_fixture(t.path("notes.ld"), PACKAGE_NOTES);
    // What gcc -O1 -ffunction-sections emits for `int fN(int x) { return x + N; }`.
    let mut asm = String::new();
    for i in 0..8300 {
        asm.push_str(&format!(
            ".section .text.f{i},\"ax\",@progbits\n.globl f{i}\n.type f{i}, @function\n\
             f{i}:\n\tleal {i}(%rdi), %eax\n\tret\n.size f{i}, .-f{i}\n"
        ));
    }
    asm.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    write_fixture(t.path("many.s"), asm);
    write_fixture(t.path("main.c"), "int f8299(int);\nint main(void) { return f8299(1) - 8300; }\n");
    let bald = driver_dir(&t, "bald-bin", &bald_bfd_executable());

    let mut bad = Vec::new();
    for (name, script) in [("notes", "-Wl,-dT,notes.ld"), ("plain", "")] {
        let out_name = format!("many-{name}");
        let mut args = vec!["-O1", "main.c", "many.s", "-o", &out_name];
        if !script.is_empty() {
            args.push(script);
        }
        let out = gcc_with(&t, &bald, &args);
        if !out.status.success() {
            bad.push(format!("{name}: {}", String::from_utf8_lossy(&out.stderr).trim()));
            continue;
        }
        let run = Command::new(t.path(&out_name)).status().expect("run program");
        if run.code() != Some(0) {
            bad.push(format!("{name}: program exited {run:?}"));
        }
    }
    if let Some(gnu) = Path::new(GNU_LD_244).exists().then(|| driver_dir(&t, "gnu-bin", Path::new(GNU_LD_244))) {
        let out = gcc_with(&t, &gnu, &["-O1", "main.c", "many.s", "-Wl,-dT,notes.ld", "-o", "many-gnu"]);
        assert!(out.status.success(), "GNU ld 2.44: {}", String::from_utf8_lossy(&out.stderr));
    }
    assert!(bad.is_empty(), "GNU ld 2.44 links 8300 .text.* inputs with an INSERT script:\n{}", bad.join("\n"));
}
