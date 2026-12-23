#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

//! Link each set of flags for real, then check both the original and
//! incompatible command/image pairs under each Bald personality.
use bald_validate::{Error, validate_invocation};
use bald_validate_invocation::{Invocation, capture};
use std::{
    ffi::OsString,
    fs,
    os::unix::process::CommandExt,
    path::{Path, PathBuf},
    process::Command,
};

struct Fixture {
    temp: tempfile::TempDir,
    linker: PathBuf,
    driver: &'static str,
}

impl Fixture {
    fn assemble(&self, file: &str, src: &str) {
        let dir = self.temp.path();
        fs::write(dir.join("input.s"), format!("{src}\n.section .note.GNU-stack,\"\",@progbits\n")).unwrap();
        assert!(Command::new("as").current_dir(dir).args(["--64", "-o", file, "input.s"]).status().unwrap().success());
    }

    // Clang's integrated assembler emits .llvm_addrsig for the ICF fixtures.
    fn assemble_clang(&self, file: &str, source: &str) {
        let dir = self.temp.path();
        fs::write(dir.join("twin.s"), source).unwrap();
        assert!(Command::new("clang").current_dir(dir).args(["-c", "-o", file, "twin.s"]).status().unwrap().success());
    }

    fn args(&self, words: &str) -> Vec<OsString> {
        [self.driver, "--no-fork", "--no-incremental", "-o", "out"]
            .into_iter()
            .chain(words.split_whitespace())
            .map(OsString::from)
            .collect()
    }

    fn command(&self, words: &str) -> Command {
        let mut ld = Command::new(&self.linker);
        ld.current_dir(self.temp.path()).arg0(self.driver).args(&self.args(words)[1..]);
        ld
    }

    fn capture(&self, words: &str) -> Invocation {
        capture(self.temp.path(), &self.args(words)).unwrap()
    }

    fn verified(&self, words: &str) -> Vec<u8> {
        let run = self.command(words).output().unwrap();
        assert!(run.status.success(), "{words}: {run:?}");
        let image = fs::read(self.temp.path().join("out")).unwrap();
        let request = self.capture(words);
        validate_invocation(&request, &image).unwrap_or_else(|e| panic!("{} {words}: {e}", self.driver));
        image
    }

    fn contradiction(&self, words: &str, image: &[u8]) {
        let result = validate_invocation(&self.capture(words), image);
        assert!(matches!(result, Err(Error::Contradiction(_))), "{} {words}: {result:?}", self.driver);
    }
}

fn both(test: impl Fn(&Fixture)) {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    for driver in ["ld.bfd", "ld.lld"] {
        let f = Fixture {
            temp: tempfile::tempdir().unwrap(),
            linker: fs::canonicalize(Path::new(&linker)).unwrap(),
            driver,
        };
        f.assemble(
            "start.o",
            ".globl _start\n_start: ret\n.data\n.type local,@object\nlocal: .long 1\n.size local,.-local",
        );
        test(&f);
    }
}

#[test]
fn placement_symbols_and_build_ids() {
    both(|f| {
        let plain = f.verified("-static start.o");
        f.contradiction("-static --discard-all start.o", &plain);
        f.verified("-static --discard-all --warn-common --no-undefined start.o");
        let base = f.verified("-static --image-base=0x200000 -z separate-code --defsym=value=17 start.o");
        for options in ["--image-base=0x300000 --defsym=value=17", "--image-base=0x200000 --defsym=value=0x12"] {
            f.contradiction(&format!("-static {options} start.o"), &base);
        }
        let pie = f.verified("-pie --section-start=.text=0x500000 start.o");
        f.contradiction("-pie --section-start=.text=0x501000 start.o", &pie);
        let uuid = f.verified("-static --build-id=uuid start.o");
        f.contradiction("-static --build-id=md5 start.o", &uuid);
        f.contradiction("-static --build-id=uuid start.o", &plain);
    })
}

#[test]
fn only_lld_supersedes_an_invalid_earlier_option() {
    both(|f| {
        for (option, value) in [("image-base", "0x600000"), ("hash-style", "gnu")] {
            for reverse in [false, true] {
                let (first, last) = if reverse { (value, "xyz") } else { ("xyz", value) };
                let args = format!("-static --{option}={first} --{option}={last} start.o");
                if f.driver == "ld.lld" && !reverse {
                    f.verified(&args);
                } else {
                    assert!(capture(f.temp.path(), &f.args(&args)).is_err());
                    assert!(!f.command(&args).output().unwrap().status.success());
                }
            }
        }
    })
}

#[test]
fn forced_and_wrapped_symbols_pull_lazy_members() {
    both(|f| {
        f.assemble("callee.o", ".globl callee\n.type callee,@function\ncallee: ret\n.size callee,.-callee");
        f.assemble("wrap.o",".globl __wrap_callee\n.type __wrap_callee,@function\n__wrap_callee: call __real_callee\nret\n.size __wrap_callee,.-__wrap_callee");
        assert!(
            Command::new("ar")
                .current_dir(f.temp.path())
                .args(["crs", "lib.a", "wrap.o", "callee.o"])
                .status()
                .unwrap()
                .success()
        );
        let bare = f.verified("-static --gc-sections start.o lib.a");
        for root in ["-u callee", "--require-defined=callee", "--undefined=callee"] {
            let command = format!("-static --gc-sections {root} start.o lib.a");
            if f.driver == "ld.lld" && root.starts_with("--require-defined") {
                assert!(capture(f.temp.path(), &f.args(&command)).is_err());
                continue;
            }
            f.verified(&command);
            f.contradiction(&command, &bare);
        }
        fs::write(f.temp.path().join("root.ld"), "EXTERN(callee)").unwrap();
        f.verified("-static --gc-sections root.ld start.o lib.a");
        let nested = "-static --start-group --push-state --whole-archive --start-group lib.a --end-group --pop-state start.o --end-group start.o";
        if f.driver == "ld.bfd" {
            let cmd = f.capture(nested);
            assert_eq!(cmd.inputs[0].group, cmd.inputs[1].group);
            assert!(cmd.inputs[0].state.whole_archive);
            assert!(!cmd.inputs[1].state.whole_archive);
            assert_eq!(cmd.inputs[2].group, None);
            f.verified("-static -u callee --start-group start.o --start-group lib.a --end-group --end-group");
        } else {
            assert!(capture(f.temp.path(), &f.args(nested)).is_err());
        }
        f.assemble("call.o", ".globl _start\n_start: call callee\nret");
        let wrapped = f.verified("-static --wrap=callee call.o lib.a");
        let mut wrong = wrapped.clone();
        let parsed = bald_validate_elf::parse(&wrapped).unwrap();
        let symbol = |name: &[u8]| parsed.symbols.iter().find(|s| s.name == name).unwrap().value;
        let text = parsed.sections.iter().find(|s| s.name == b".text").unwrap();
        let field = (text.offset + symbol(b"_start") - text.addr + 1) as usize;
        let disp = (symbol(b"callee") as i64 - symbol(b"_start") as i64 - 5) as i32;
        wrong[field..field + 4].copy_from_slice(&disp.to_le_bytes());
        f.contradiction("-static --wrap=callee call.o lib.a", &wrong);
    })
}

#[test]
fn explicit_script_checks_the_selected_input_and_page_addresses() {
    both(|f| {
        let path = f.temp.path().join("page.ld");
        let script = "SECTIONS { . = 0x500000; .text : { *(.text) } . = 0x501000; .data : { *(.data) } }";
        fs::write(&path, script).unwrap();
        let words = "-static -T page.ld start.o";
        let image = f.verified(words);
        fs::write(&path, script.replace("0x501000", "0x502000")).unwrap();
        f.contradiction(words, &image);
        fs::write(&path, script.replace("*(.text)", "*(.text*)")).unwrap();
        f.verified(words);
        for unsupported in ["*(.text[)", "*(.text[9-0])", "*()", "*(SORT_BY_SIZE(.text*))"] {
            fs::write(&path, script.replace("*(.text)", unsupported)).unwrap();
            assert!(capture(f.temp.path(), &f.args(words)).is_err());
        }
    })
}

#[test]
fn wildcard_scripts_cover_suffixed_contributions_only_when_requested() {
    both(|f| {
        f.assemble("main.o", ".globl _start\n_start: call target\n.section .text.more,\"ax\"\ntarget: ret");
        let path = f.temp.path().join("wild.ld");
        let script = "SECTIONS { . = 0x400000; .text : { *(.text*) } }";
        fs::write(&path, script).unwrap();
        let words = "-static -T wild.ld main.o";
        let image = f.verified(words);
        let out = bald_validate_elf::parse(&image).unwrap();
        let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
        let mut bad = image.clone();
        bad[(text.offset + text.size - 1) as usize] ^= 1;
        f.contradiction(words, &bad);
        fs::write(&path, script.replace("0x400000", "0x500000")).unwrap();
        f.contradiction(words, &image);
        fs::write(&path, script.replace(".text*", ".text")).unwrap();
        f.contradiction(words, &image);
        let orphan = f.verified(words);
        fs::write(&path, script).unwrap();
        f.contradiction(words, &orphan);
    })
}

#[test]
fn static_icf_uses_section_extents_for_sizeless_assembly_labels() {
    both(|f| {
        f.assemble("main.o", ".globl _start\n_start: call a\ncall b\nret");
        for name in ["a", "b"] {
            f.assemble(&format!("{name}.o"), &format!(".section .text.{name},\"ax\"\n.globl {name}\n{name}: ret"));
        }
        let words = "-static --gc-sections --icf=all main.o a.o b.o";
        let image = f.verified(words);
        let checked = validate_invocation(&f.capture(words), &image).unwrap();
        assert_eq!(checked.folded, 1);
        let out = bald_validate_elf::parse(&image).unwrap();
        let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
        for offset in [0, 1, text.size - 1] {
            let mut bad = image.clone();
            bad[(text.offset + offset) as usize] ^= 1;
            f.contradiction(words, &bad);
        }
        f.contradiction(&format!("--keep-unique=b {words}"), &image);
    })
}

#[test]
fn static_zlib_checks_embedded_debug_headers_streams_and_contents() {
    both(|f| {
        f.verified("-static --compress-debug-sections=zlib start.o");
        let words = "-static --compress-debug-sections=zlib debug.o";
        let source = ".globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.balign 4\n.fill 4096,1,0x41\n.section .debug_abbrev,\"\",@progbits\n.byte 1";
        f.assemble("debug.o", source);
        let image = f.verified(words);
        let out = bald_validate_elf::parse_companion(&image).unwrap();
        let info = out.sections.iter().find(|s| s.name == b".debug_info").unwrap();
        assert_eq!(info.flags, 0x800);
        let small = out.sections.iter().find(|s| s.name == b".debug_abbrev").unwrap();
        assert_eq!(small.flags, 0);
        for position in [0, 4, 8, 16, 24, info.size - 1] {
            let mut bad = image.clone();
            bad[(info.offset + position) as usize] ^= 1;
            f.contradiction(words, &bad);
        }
        let mut bad = image.clone();
        bad[small.offset as usize] ^= 1;
        f.contradiction(words, &bad);
        let uncompressed = f.verified("-static debug.o");
        f.contradiction(words, &uncompressed);
        f.assemble("debug.o", &source.replace("0x41", "0x42"));
        f.contradiction(words, &image);
        assert!(capture(f.temp.path(), &f.args("-static --compress-debug-sections=unknown debug.o")).is_err());
    })
}

#[test]
fn static_zlib_preserves_runtime_checks_and_debug_exclusions() {
    both(|f| {
        f.assemble(
            "debug.o",
            ".globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.quad _start\n.zero 1024",
        );
        let words = "-static --compress-debug-sections=zlib debug.o";
        let image = f.verified(words);
        let checked = validate_invocation(&f.capture(words), &image).unwrap();
        assert_eq!(checked.excluded_debug.fields, 1);
        let out = bald_validate_elf::parse_companion(&image).unwrap();
        let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
        let mut bad = image.clone();
        bad[text.offset as usize] ^= 1;
        f.contradiction(words, &bad);
    })
}

#[test]
fn static_zlib_checks_aligned_inputs_and_merged_debug_strings() {
    both(|f| {
        f.assemble(
            "first.o",
            ".globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.byte 42\n.section .debug_str,\"MS\",@progbits,1\n.asciz \"testcopy\"\n.asciz \"copy\"",
        );
        f.assemble(
            "second.o",
            ".section .debug_info,\"\",@progbits\n.balign 128\n.fill 8192,1,0x41\n.section .debug_str,\"MS\",@progbits,1\n.asciz \"testcopy\"\n.asciz \"tail\"",
        );
        let words = "-static --compress-debug-sections=zlib first.o second.o";
        let image = f.verified(words);
        let out = bald_validate_elf::parse_companion(&image).unwrap();
        let strings = out.sections.iter().find(|s| s.name == b".debug_str").unwrap();
        let mut bad = image.clone();
        bad[strings.offset as usize] ^= 1;
        f.contradiction(words, &bad);
    })
}

#[test]
fn a_forced_reference_alone_retains_an_as_needed_library() {
    both(|f| {
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        let words =
            "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -u foo start.o --as-needed libfoo.so";
        let image = f.verified(words);
        let names = bald_validate_elf::parse_pie(&image).unwrap();
        let strings = names.sections.iter().find(|s| s.name == b".dynstr").unwrap();
        assert!(strings.data.windows(10).any(|s| s == b"libfoo.so\0"));
        let symbols = names.sections.iter().find(|s| s.name == b".dynsym").unwrap();
        assert_eq!(symbols.size, if f.driver == "ld.bfd" { 48 } else { 24 });
        let mut wrong = image.clone();
        let offset = strings.data.windows(10).position(|s| s == b"libfoo.so\0").unwrap();
        wrong[strings.offset as usize + offset] ^= 1;
        f.contradiction(words, &wrong);
    })
}

#[test]
fn hosted_wrap_pulls_the_wrapper_and_binds_real_to_the_provider() {
    both(|f| {
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble("main.o", ".globl _start\n_start: call foo\nret");
        f.assemble(
            "wrapper.o",
            ".globl __wrap_foo\n.type __wrap_foo,@function\n__wrap_foo: call __real_foo\nret\n.size __wrap_foo,.-__wrap_foo",
        );
        assert!(
            Command::new("ar")
                .current_dir(f.temp.path())
                .args(["crs", "libwrap.a", "wrapper.o"])
                .status()
                .unwrap()
                .success()
        );
        let args = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -z relro --no-undefined --no-export-dynamic main.o libwrap.a libfoo.so";
        let wrapped = format!("--wrap=foo {args}");
        let image = f.verified(&wrapped);
        let plain = f.verified(args);
        f.contradiction(&wrapped, &plain);
        f.contradiction(&wrapped.replace("--no-export-dynamic", "--export-dynamic"), &image);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let relro = elf.segments.iter().position(|p| p.kind == 0x6474_e552).unwrap();
        let header = elf.phoff as usize + relro * 56;
        let mut unprotected = image.clone();
        unprotected[header..header + 4].fill(0);
        f.contradiction(&wrapped, &unprotected);
        let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
        let mut redirected = image.clone();
        // Bypass the wrapper and branch to the PLT entry used by __real_foo.
        let plt = elf.sections.iter().find(|s| s.name == b".plt").unwrap();
        let displacement = (plt.addr + 16) as i64 - elf.entry as i64 - 5;
        let offset = (text.offset + elf.entry - text.addr + 1) as usize;
        redirected[offset..offset + 4].copy_from_slice(&(displacement as i32).to_le_bytes());
        f.contradiction(&wrapped, &redirected);
    })
}

#[test]
fn lld_does_not_validate_a_use_through_the_original_definition_as_unwrapped() {
    both(|f| {
        f.assemble("main.o", ".globl _start,foo,__wrap_foo\n_start: call foo\nret\nfoo: ret\n__wrap_foo: ret");
        let plain = f.verified("-static main.o");
        let cmd = f.capture("-static --wrap=foo main.o");
        let verdict = validate_invocation(&cmd, &plain);
        if f.driver == "ld.lld" {
            assert!(
                matches!(verdict, Err(Error::Unsupported(ref s)) if s.contains("wrapped definition")),
                "{verdict:?}"
            );
        } else {
            verdict.unwrap();
        }
    })
}

#[test]
fn hosted_icf_checks_each_plt_reference_and_keeps_ordinary_code() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        // The entry fragment has no whole-function anchor. It must still
        // be placed independently alongside the shared body.
        f.assemble("start.o", ".globl _start\n_start: call a\ncall b\nret");
        let twin = |name: &str, import: &str| {
            f.assemble(
                &format!("{name}.o"),
                &format!(
                    ".section .text.{name},\"ax\",@progbits\n.globl {name}\n.type {name},@function\n{name}: call {import}@PLT\nret\n.size {name},.-{name}"
                ),
            );
        };
        twin("a", "foo");
        twin("b", "foo");
        let words = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both --gc-sections --icf=all start.o a.o b.o libfoo.so";
        let image = f.verified(words);
        let checked = validate_invocation(&f.capture(words), &image).unwrap();
        assert!(checked.checks.folding && checked.checks.dynamic);
        assert_eq!(checked.folded, 1);
        f.contradiction(&format!("--keep-unique=b {words}"), &image);
        for unsupported in [words.replace("--icf=all", "--icf=safe"), format!("--strip-all {words}")] {
            let result = validate_invocation(&f.capture(&unsupported), &image);
            assert!(matches!(result, Err(Error::Unsupported(_))), "{result:?}");
        }
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
        let a = elf.symbols.iter().find(|s| s.name == b"a").unwrap();
        for start in [elf.entry, a.value] {
            let mut bad = image.clone();
            bad[(text.offset + start - text.addr + 1) as usize] ^= 1;
            f.contradiction(words, &bad);
        }
        // Script-private functions still need an independent proof of
        // identity when their output symbols become local.
        fs::write(f.temp.path().join("list.map"), "{ global: _start; local: *; };").unwrap();
        let scripted = format!("-export-dynamic --version-script=list.map --undefined-version {words}");
        let hidden = f.verified(&scripted);
        let names = bald_validate_elf::parse_pie(&hidden).unwrap();
        for name in [b"a", b"b"] {
            assert_eq!(names.symbols.iter().find(|s| s.name == name).unwrap().bind, 0);
        }
        assert_eq!(validate_invocation(&f.capture(&scripted), &hidden).unwrap().folded, 1);
        twin("b", "bar");
        let changed = validate_invocation(&f.capture(words), &image);
        assert!(matches!(&changed, Err(Error::Contradiction(s)) if s.contains("target class")), "{changed:?}");
    })
}

#[test]
fn shared_defs_checks_only_live_imports_and_retains_exports() {
    both(|f| {
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        let source = |import: &str| {
            f.assemble(
                "main.o",
                &format!(
                    r#"
.section .text.api,"ax",@progbits
.globl api
.type api,@function
api: call {import}@PLT
ret
.size api,.-api
.section .text.dead,"ax",@progbits
dead: call unknown@PLT
ret
"#
                ),
            );
        };
        source("foo");
        let words = "-shared --gc-sections --hash-style=gnu -z relro -z text -z defs -z nocopyreloc -soname libapi.so main.o libfoo.so";
        let image = f.verified(words);
        let cmd = f.capture(words);
        assert!(cmd.symbols.no_undefined);
        assert_eq!(cmd.symbols, f.capture(&words.replace("-z defs", "--no-undefined")).symbols);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        assert!(elf.symbols.iter().any(|s| s.name == b"api"));
        assert!(!elf.symbols.iter().any(|s| s.name == b"dead"));
        let rela = elf.sections.iter().find(|s| s.name == b".rela.plt").unwrap();
        let mut bad = image.clone();
        let at = rela.offset as usize + 8;
        bad[at..at + 4].copy_from_slice(&5u32.to_le_bytes());
        let verdict = validate_invocation(&cmd, &bad);
        assert!(matches!(&verdict, Err(Error::Contradiction(s)) if s.contains("nocopyreloc")), "{verdict:?}");
        source("bar");
        assert!(!f.command(words).output().unwrap().status.success());
        let verdict = validate_invocation(&f.capture(words), &image);
        assert!(matches!(&verdict, Err(Error::Contradiction(s)) if s.contains("missing provider")), "{verdict:?}");
    })
}

#[test]
fn xray_tables_follow_their_text_through_collection() {
    both(|f| {
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble(
            "xray.o",
            r#"
.globl _start
.weak __start_xray_instr_map, __stop_xray_fn_idx
_start: call foo
lea __start_xray_instr_map(%rip), %rax
lea __stop_xray_fn_idx(%rip), %rax
ret
.macro tables owner, label
.section xray_instr_map,"ao",@progbits,\owner
.Lmap\@: .quad \label - ., \label - .
.byte 3
.zero 15
.section xray_fn_idx,"ao",@progbits,\owner
.p2align 3
.quad .Lmap\@ - ., 1
.endm
tables .text, _start
.section .text.unused,"ax",@progbits
.Lunused: ret
tables .text.unused, .Lunused
"#,
        );
        let opts = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -s xray.o libfoo.so";
        let gc = format!("--gc-sections {opts}");
        let args = if f.driver == "ld.lld" { &gc } else { opts };
        let image = f.verified(args);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
        let map = section(b"xray_instr_map");
        let index = section(b"xray_fn_idx");
        let count = if f.driver == "ld.lld" {
            1
        } else {
            let verdict = validate_invocation(&f.capture(&gc), &image);
            assert!(matches!(verdict, Err(Error::Unsupported(ref s)) if s.contains("GNU XRay")), "{verdict:?}");
            2
        };
        assert_eq!((map.size, index.size), (32 * count, 16 * count));
        let sections = u64::from_le_bytes(image[40..48].try_into().unwrap());
        let row = elf.sections.iter().position(|s| s.name == index.name).unwrap();
        let owner = sections + 64 * row as u64 + 40;
        let boundary = section(b".text").offset + 8;
        for at in [map.offset, map.offset + 16, index.offset, index.offset + 8, owner, boundary] {
            let mut bad = image.clone();
            bad[at as usize] ^= 1;
            f.contradiction(args, &bad);
        }
    })
}

#[test]
fn selected_archive_member_keeps_its_exact_import_version() {
    both(|f| {
        let dir = f.temp.path();
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        fs::write(dir.join("version.map"), "ABI_1 { global: foo; };").unwrap();
        assert!(
            Command::new("ld.bfd")
                .current_dir(dir)
                .args(["-shared", "-soname", "libfoo.so", "--version-script=version.map", "-o", "libfoo.so", "foo.o"])
                .status()
                .unwrap()
                .success()
        );
        f.assemble("entry.o", ".globl _start\n_start: call helper\nret");
        f.assemble("helper.o", ".globl helper\n.symver required,foo@ABI_1\nhelper: call required@PLT\nret");
        assert!(Command::new("ar").current_dir(dir).args(["crs", "lib.a", "helper.o"]).status().unwrap().success());
        let args = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both entry.o lib.a libfoo.so";
        let image = f.verified(args);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let versions = elf.sections.iter().find(|s| s.name == b".gnu.version").unwrap();
        let mut bad = image.clone();
        let version = versions.offset as usize + 2;
        bad[version..version + 2].copy_from_slice(&1u16.to_le_bytes());
        f.contradiction(args, &bad);
        assert!(matches!(validate_invocation(&f.capture("-static entry.o lib.a"), &image), Err(Error::Unsupported(_))));
    })
}

#[test]
fn lld_executable_selects_the_default_archive_alias_and_preserves_the_target() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble("main.o", ".globl _start\n_start: call answer\ncall foo\nret");
        f.assemble(
            "alias.o",
            r#"
.section .text.old,"ax"
.globl old
.type old,@function
old: ret
.size old,.-old
.symver old,answer@V1
.section .text.new,"ax"
.globl new
.type new,@function
new: ret
.size new,.-new
.symver new,answer@@V2
"#,
        );
        assert!(
            Command::new("ar")
                .current_dir(f.temp.path())
                .args(["crs", "libalias.a", "alias.o"])
                .status()
                .unwrap()
                .success()
        );
        let args = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -z relro --no-export-dynamic main.o libalias.a libfoo.so";
        let image = f.verified(args);
        f.verified(&format!("--gc-sections {args}"));
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        let address = |name: &[u8]| out.symbols.iter().find(|s| s.name == name).unwrap().value;
        assert_eq!(address(b"answer"), address(b"new"));
        let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
        let offset = (text.offset + out.entry - text.addr + 1) as usize;
        let mut changed = image.clone();
        changed[offset..offset + 4]
            .copy_from_slice(&((address(b"old") as i64 - out.entry as i64 - 5) as i32).to_le_bytes());
        f.contradiction(args, &changed);
        f.assemble("competes.o", ".globl answer\nanswer: ret");
        let cmd = f.capture(&format!("{args} competes.o"));
        assert!(matches!(validate_invocation(&cmd,&image),Err(Error::Unsupported(s)) if s.contains("version alias")));
    })
}

#[test]
fn lld_hosted_named_sections_use_live_permissions_and_exact_bounds() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble(
            "records.o",
            r#"
.globl _start
_start: call foo
call hook
lea __start_records(%rip), %rax
lea __stop_records(%rip), %rax
lea desc(%rip), %rax
ret
.section extra_code,"ax",@progbits
hook: ret
.section descriptors,"a",@progbits
desc: .long 21
.section unused_records,"a",@progbits
.long 22
.section records,"aR",@progbits
.long 23
"#,
        );
        // The live boundary reference must keep this second, unmarked part.
        f.assemble("more.o", ".section records,\"aw\",@progbits\n.p2align 3\n.quad 24\n.section extra_code,\"axR\",@progbits\n.p2align 3\nret");
        let args = "--gc-sections -pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both records.o more.o libfoo.so";
        let image = f.verified(args);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
        let records = section(b"records");
        assert_eq!((records.flags & 7, records.align, records.size), (3, 8, 16));
        assert!(!elf.sections.iter().any(|s| s.name == b"unused_records"));
        let shoff = u64::from_le_bytes(image[40..48].try_into().unwrap());
        let row = elf.sections.iter().position(|s| s.name == records.name).unwrap();
        let code = section(b"extra_code");
        assert_eq!(code.size, 9);
        let mut bad = image.clone();
        bad[code.offset as usize + 1..code.offset as usize + 8].fill(0);
        f.contradiction(args, &bad);
        for at in [
            records.offset,
            records.offset + 4,
            records.offset + 8,
            section(b"extra_code").offset,
            section(b"descriptors").offset,
            section(b".text").offset + 13,
            shoff + 64 * row as u64 + 8,
        ] {
            let mut changed = image.clone();
            changed[at as usize] ^= 1;
            f.contradiction(args, &changed);
        }

        // The empty read-only declaration contributes no bytes. The
        // writable payload still determines the extent and permissions.
        f.assemble("hidden.o", ".section records,\"a\",@progbits\n.text\n.globl _start\n.hidden __start_records, __stop_records\n_start: call foo\nlea __start_records(%rip),%rax\nlea __stop_records(%rip),%rax\nret");
        let opts = args.replace("records.o", "hidden.o");
        let image = f.verified(&opts);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let records = elf.sections.iter().find(|s| s.name == b"records").unwrap();
        assert_eq!((records.flags, records.size, records.align), (3, 8, 8));
        let at = elf.sections.iter().find(|s| s.name == b".symtab").unwrap().offset as usize;
        let idx = elf.symbols.iter().position(|s| s.name == b"__start_records").unwrap();
        assert_eq!((elf.symbols[idx].bind, elf.symbols[idx].vis), (0, 2));
        for offset in [4, 5, 8] {
            let mut bad = image.clone();
            bad[at + 24 * idx + offset] ^= 1;
            f.contradiction(&opts, &bad);
        }
    });
}

#[test]
fn lld_dso_reference_changes_archive_placement_and_comdat_winner() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("entry.o", ".globl _start\n_start: call b\ncall foo\nret");
        for (name, body, winner) in [("a", "mov $7,%eax", "mov $7,%eax"), ("b", "call a\ncall pick", "xor %eax,%eax")] {
            f.assemble(
                &format!("{name}.o"),
                &format!(
                    r#"
.globl {name}
.type {name},@function
{name}: {body}
ret
.size {name},.-{name}
.section .text.pick,"axG",@progbits,pick,comdat
.weak pick
.hidden pick
.type pick,@function
pick: {winner}
ret
.size pick,.-pick
"#
                ),
            );
        }
        assert!(
            Command::new("ar")
                .current_dir(f.temp.path())
                .args(["crsT", "thin.a", "a.o", "b.o"])
                .status()
                .unwrap()
                .success()
        );
        // b pulls the preceding a. The DSO reference changes which member
        // comes first, even though both are selected before the DSO.
        for (calls_a, body) in
            [(false, ""), (true, ".type a,@function\ncall a@PLT"), (true, ".weak a\n.type a,@function\ncall a@PLT")]
        {
            f.assemble("foo.o", &format!(".globl foo\n.type foo,@function\nfoo: {body}\nret\n.size foo,.-foo"));
            assert!(f.command("-shared --hash-style=both -soname libfoo.so foo.o").status().unwrap().success());
            fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
            let args = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both --gc-sections --export-dynamic entry.o thin.a libfoo.so";
            let image = f.verified(args);
            let out = bald_validate_elf::parse_pie(&image).unwrap();
            let symbol = |name: &[u8]| out.symbols.iter().find(|s| s.name == name).unwrap();
            assert_eq!(symbol(b"b").value < symbol(b"a").value, calls_a);
            let pick = symbol(b"pick");
            assert_eq!(pick.size, if calls_a { 3 } else { 6 });
            let section = out.sections[pick.section];
            let mut changed = image.clone();
            changed[(section.offset + pick.value - section.addr) as usize] ^= 1;
            f.contradiction(args, &changed);
        }
    })
}

#[test]
fn lld_wrapped_archive_pulls_keep_the_first_weak_definition_in_extraction_order() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble("main.o", ".globl _start\n_start: call trigger\ncall foo\nret");
        f.assemble("early.o", ".globl dep\ndep: ret\n.weak winner\nwinner: .byte 2");
        f.assemble("late.o", ".globl trigger\ntrigger: call dep\nret\n.weak winner\nwinner: .byte 3");
        assert!(
            Command::new("ar")
                .current_dir(f.temp.path())
                .args(["crs", "libtrigger.a", "early.o", "late.o"])
                .status()
                .unwrap()
                .success()
        );
        let args = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -z relro --no-export-dynamic --wrap=unused main.o libtrigger.a libfoo.so";
        let image = f.verified(args);
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
        let winner = out.symbols.iter().find(|s| s.name == b"winner").unwrap();
        let offset = (text.offset + winner.value - text.addr) as usize;
        assert_eq!(image[offset], 3);
        let mut changed = image.clone();
        changed[offset] = 2;
        f.contradiction(args, &changed);
    })
}

#[test]
fn lld_wrapped_local_function_pointer_uses_wrapper_without_renaming_definition() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble(
            "main.o",
            r#"
.globl _start,foo,__wrap_foo,hook
_start: ret
.type foo,@function
foo: ret
.size foo,.-foo
.type __wrap_foo,@function
__wrap_foo: ret
.size __wrap_foo,.-__wrap_foo
.data
.type hook,@object
hook: .quad foo
.size hook,.-hook
"#,
        );
        let plain = f.verified("-static main.o");
        let args = "-static --wrap=foo main.o";
        let image = f.verified(args);
        let out = bald_validate_elf::parse(&image).unwrap();
        let address = |name: &[u8]| out.symbols.iter().find(|s| s.name == name).unwrap().value;
        let data = out.sections.iter().find(|s| s.name == b".data").unwrap();
        let at = (address(b"hook") - data.addr) as usize;
        assert_eq!(&data.data[at..at + 8], &address(b"__wrap_foo").to_le_bytes());
        assert_ne!(address(b"foo"), address(b"__wrap_foo"));
        f.contradiction(args, &plain);
    })
}

#[test]
fn lld_hosted_common_precedes_ordinary_bss() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        let provider = ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo";
        let library = |source: &str| {
            f.assemble("foo.o", source);
            f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
            fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        };
        library(provider);
        let main = r#"
.globl _start
_start: call foo
call read_cap
lea cap(%rip), %rax
lea buffer(%rip), %rax
ret
.comm cap,40,4
.bss
.p2align 4
buffer: .zero 12
"#;
        let read = ".globl read_cap\nread_cap: lea cap(%rip), %rax\nret";
        let args = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -z relro --no-export-dynamic main.o read.o libfoo.so";
        let gc = format!("--gc-sections {args}");
        let check = |args: &str, bind, vis, align| {
            let image = f.verified(args);
            let out = bald_validate_elf::parse_pie(&image).unwrap();
            let bss = out.sections.iter().find(|s| s.name == b".bss").unwrap();
            let symtab = out.sections.iter().find(|s| s.name == b".symtab").unwrap();
            let (row, cap) = out.symbols.iter().enumerate().find(|(_, s)| s.name == b"cap").unwrap();
            assert_eq!((cap.bind, cap.vis, cap.value, cap.size), (bind, vis, bss.addr, 40));
            assert_eq!((bss.align, bss.size), (align, 60));
            for (offset, mask) in [(4, 0x30), (5, 2), (6, 1), (8, 1), (16, 1)] {
                let mut bad = image.clone();
                bad[symtab.offset as usize + 24 * row + offset] ^= mask;
                f.contradiction(args, &bad);
            }
            image
        };
        f.assemble("main.o", &format!(".hidden cap\n{main}"));
        f.assemble("read.o", read);
        check(&gc, 0, 2, 16);
        // The larger declaration supplies the size, the smaller one the
        // alignment. References in both objects must use the same slot.
        f.assemble("main.o", main);
        f.assemble("read.o", &format!(".comm cap,16,32\n{read}"));
        let image = check(args, 1, 0, 32);
        assert!(
            matches!(validate_invocation(&f.capture(&gc), &image), Err(Error::Unsupported(s)) if s.contains("COMMON"))
        );
        // COMMON has no regular input section to justify an automatic export.
        library(&format!("{provider}\n.bss\n.globl cap\n.type cap,@object\ncap: .zero 40\n.size cap,.-cap"));
        assert!(
            matches!(validate_invocation(&f.capture(args), &image), Err(Error::Unsupported(s)) if s.contains("export storage"))
        );
    })
}

#[test]
fn regular_object_overrides_a_compatible_provider_without_export_dynamic() {
    for (binding, storage, value) in [(".weak", ".data", ".quad 42"), (".globl", ".bss", ".zero 8")] {
        both(|f| {
            let provider = format!(
                ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo\n.data\n{binding} token\n.type token,@object\ntoken: .quad 5\n.size token,.-token"
            );
            f.assemble("provider.o", &provider);
            f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
            fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
            let body = format!(
                ".globl _start\n_start: call foo\nret\n{storage}\n.globl token\n.type token,@object\ntoken: {value}\n.size token,.-token"
            );
            f.assemble("main.o", &body);
            let args = "-pie --gc-sections --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -z relro --no-export-dynamic main.o libfoo.so";
            let command = if f.driver == "ld.lld" { args.to_string() } else { args.replace("--gc-sections", "") };
            let args = command.as_str();
            let image = f.verified(args);
            let out = bald_validate_elf::parse_pie(&image).unwrap();
            let dynsym = out.sections.iter().find(|s| s.name == b".dynsym").unwrap();
            let row = dynsym.data.as_chunks::<24>().0.iter().position(|s| s[4] == 0x11).unwrap();
            for offset in [4, 5, 6, 8, 16] {
                let mut changed = image.clone();
                changed[dynsym.offset as usize + 24 * row + offset] ^= if offset == 4 { 0x30 } else { 1 };
                f.contradiction(args, &changed);
            }
            let unsupported = |source: &str| {
                f.assemble("main.o", source);
                assert!(
                    matches!(validate_invocation(&f.capture(args), &image), Err(Error::Unsupported(s)) if s.contains("executable export"))
                );
            };
            unsupported(&body.replace(value, ".zero 4"));
            if binding == ".globl" {
                unsupported(&body.replace(".globl token", ".weak token"));
            }
        })
    }
}

#[test]
fn lld_shared_local_zero_sized_object_is_not_an_export() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble(
            "local.o",
            r#"
.globl foo, label
.type foo,@function
foo: call other
lea label(%rip), %rax
ret
.size foo,.-foo
.section .rodata,"a",@progbits
.type label,@object
label: .byte 42
"#,
        );
        f.assemble("provider.o", ".globl other\n.type other,@function\nother: ret\n.size other,.-other");
        f.verified("-shared --hash-style=both -soname libother.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libother.so")).unwrap();
        let words =
            "-shared -soname libdemo.so --hash-style=both --gc-sections --version-script=map local.o libother.so";
        let script = f.temp.path().join("map");
        fs::write(&script, "V1 { global: foo; local: *; };").unwrap();
        let image = f.verified(words);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let row = elf.symbols.iter().position(|s| s.name == b"label").unwrap();
        assert_eq!((elf.symbols[row].bind, elf.symbols[row].size), (0, 0));
        let table = elf.sections.iter().find(|s| s.name == b".symtab").unwrap();
        let mut bad = image.clone();
        bad[table.offset as usize + row * 24 + 8] ^= 1;
        f.contradiction(words, &bad);
        fs::write(script, "V1 { global: foo; label; local: *; };").unwrap();
        assert!(matches!(validate_invocation(&f.capture(words), &image), Err(Error::Unsupported(_))));
    });
}

#[test]
fn lld_crashpad_note_binds_its_pc_relative_descriptor() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        assert!(f.command("-shared -soname provider.so provider.o").status().unwrap().success());
        fs::rename(f.temp.path().join("out"), f.temp.path().join("provider.so")).unwrap();
        f.assemble(
            "note.o",
            r#"
.section .note.ABI-tag,"a",@note
.p2align 2
.long 4,16,1
.asciz "GNU"
.long 0,3,2,0
.section .note.crashpad.info,"a",@note
.p2align 2
.long 9,8,0x4f464e49
.asciz "Crashpad"
.p2align 2
.quad crash_address-.
.data
.globl crash_address
.hidden crash_address
.type crash_address,@object
crash_address: .long 123
.size crash_address,.-crash_address
.text
.globl _start
.type _start,@function
_start:
 call foo@PLT
 ret
.size _start,.-_start
"#,
        );
        let words =
            "-pie -dynamic-linker /ld.so --build-id=0x12345678 --hash-style=gnu --gc-sections note.o provider.so";
        let image = f.verified(words);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let note = elf.sections.iter().find(|s| s.name == b".note.crashpad.info").unwrap();
        for i in [0, 8, 20, 24, 31] {
            let mut changed = image.clone();
            changed[note.offset as usize + i] ^= 1;
            f.contradiction(words, &changed);
        }
    });
}

#[test]
fn hosted_icf_distinguishes_same_named_hidden_and_file_local_functions() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname provider.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("provider.so")).unwrap();
        f.assemble("start.o", ".globl _start\n_start: call a\ncall b\ncall local_caller\nret");
        for name in ["a", "b"] {
            f.assemble(
                &format!("{name}.o"),
                &format!(
                    ".section .text.{name},\"ax\",@progbits\n.globl {name}\n.hidden {name}\n.type {name},@function\n{name}: call foo@PLT\nret\n.size {name},.-{name}"
                ),
            );
        }
        // A file-local function can have the same name and extent as the
        // hidden global but different bytes and a different address.
        f.assemble(
            "caller.o",
            r#"
.globl local_caller
local_caller: call a
ret
.section .text.local,"ax",@progbits
.type a,@function
a: mov $13, %eax
ret
.size a,.-a
"#,
        );
        let words = "-pie --dynamic-linker=/ld.so --hash-style=both --gc-sections --icf=all start.o caller.o a.o b.o provider.so";
        let image = f.verified(words);
        let file = bald_validate_elf::parse_pie(&image).unwrap();
        let functions = file.symbols.iter().filter(|s| s.name == b"a").collect::<Vec<_>>();
        assert_eq!(functions.len(), 2);
        assert_eq!(functions[0].size, functions[1].size);
        assert_ne!(functions[0].value, functions[1].value);
        assert_ne!(functions[0].vis, functions[1].vis);
        assert_eq!(validate_invocation(&f.capture(words), &image).unwrap().folded, 1);
        for s in functions {
            let text = file.sections[s.section];
            let mut changed = image.clone();
            changed[(text.offset + s.value - text.addr) as usize] ^= 1;
            f.contradiction(words, &changed);
        }
    })
}

#[test]
fn hosted_icf_compares_got_and_tls_targets_before_checking_each_field() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo,bar\n.type foo,@function\n.type bar,@function\nfoo: ret\n.size foo,.-foo\nbar: ret\n.size bar,.-bar");
        f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble(
            "start.o",
            r#"
.globl _start
_start: call a
call b
ret
.section .tdata,"awT",@progbits
.globl x,y
.type x,@tls_object
.type y,@tls_object
x: .long 42
.size x,.-x
y: .long 64
.size y,.-y
"#,
        );
        let twin = |name: &str, import: &str, tls: &str| {
            f.assemble(
                &format!("{name}.o"),
                &format!(
                    ".section .text.{name},\"ax\",@progbits\n.globl {name}\n.type {name},@function\n{name}: mov {import}@GOTPCREL(%rip), %rax\ndata16 leaq {tls}@tlsgd(%rip),%rdi\n.value 0x6666\nrex64\ncall __tls_get_addr@plt\nret\n.size {name},.-{name}"
                ),
            );
        };
        twin("a", "foo", "x");
        twin("b", "foo", "x");
        let words = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both --gc-sections --icf=all start.o a.o b.o libfoo.so";
        let image = f.verified(words);
        assert_eq!(validate_invocation(&f.capture(words), &image).unwrap().folded, 1);
        let elf = bald_validate_elf::parse_pie(&image).unwrap();
        let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
        let a = elf.symbols.iter().find(|s| s.name == b"a").unwrap();
        let mut bad = image.clone();
        bad[(text.offset + a.value - text.addr + 3) as usize] ^= 1;
        f.contradiction(words, &bad);
        twin("b", "foo", "y");
        f.contradiction(words, &image);
        twin("b", "bar", "x");
        let changed = validate_invocation(&f.capture(words), &image);
        assert!(matches!(&changed, Err(Error::Contradiction(s)) if s.contains("target class")), "{changed:?}");
    });
}

#[test]
fn hosted_icf_checks_repeated_file_local_rows_at_each_proposed_address() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname provider.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("provider.so")).unwrap();
        f.assemble("start.o", ".globl _start\n_start: call ref0\ncall ref1\ncall ref2\nret");
        for (i, instruction) in ["call foo@PLT", "mov $13,%eax", "call foo@PLT"].iter().enumerate() {
            f.assemble(
                &format!("{i}.o"),
                &format!(
                    r#"
.globl ref{i}
ref{i}: call local_fn
mov ${i}, %edx
ret
.section .text.local,"ax",@progbits
.type local_fn,@function
local_fn: {instruction}
ret
.size local_fn,.-local_fn
"#
                ),
            );
        }
        let words =
            "-pie --dynamic-linker=/ld.so --hash-style=both --gc-sections --icf=all start.o 0.o 1.o 2.o provider.so";
        let image = f.verified(words);
        let file = bald_validate_elf::parse_pie(&image).unwrap();
        let functions = file.symbols.iter().filter(|s| s.name == b"local_fn").collect::<Vec<_>>();
        assert_eq!(functions.len(), 3);
        assert_eq!(functions[0].value, functions[2].value);
        assert_ne!(functions[0].value, functions[1].value);
        assert_eq!(validate_invocation(&f.capture(words), &image).unwrap().folded, 1);
        for s in functions {
            let text = file.sections[s.section];
            let mut changed = image.clone();
            changed[(text.offset + s.value - text.addr + 1) as usize] ^= 1;
            f.contradiction(words, &changed);
        }
    })
}

#[test]
fn zero_width_gc_dependencies_retain_both_targets_and_leave_the_instruction_unchanged() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("foo.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        let source = r#"
.globl _start
_start:
.reloc ., R_X86_64_NONE, retained
.reloc ., R_X86_64_NONE, item
nop
call foo
ret
.section .text.r,"ax"
.weak retained
.type retained,@function
retained: ret
.size retained,.-retained
.section .data.item,"aw"
.globl item
.type item,@object
item: .quad 5
.size item,.-item
"#;
        f.assemble("main.o", source);
        let args = "-pie --gc-sections --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both -z relro --no-export-dynamic main.o libfoo.so";
        let image = f.verified(args);
        let coverage = validate_invocation(&f.capture(args), &image).unwrap();
        assert_eq!(coverage.checked[&0]["gc_edge"], 2);
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        for name in [b"_start".as_slice(), b"retained", b"item"] {
            let symbol = out.symbols.iter().find(|s| s.name == name).unwrap();
            let section = out.sections[symbol.section];
            let mut changed = image.clone();
            changed[(section.offset + symbol.value - section.addr) as usize] ^= 1;
            f.contradiction(args, &changed);
        }
        f.assemble("main.o", &source.replace("NONE, item", "NONE, item+1"));
        assert!(
            matches!(validate_invocation(&f.capture(args),&image), Err(Error::Unsupported(s)) if s.contains("zero-width"))
        );
    })
}

#[test]
fn hosted_icf_requires_matching_retain_flags_within_each_class() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname provider.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("provider.so")).unwrap();
        f.assemble("start.o", ".globl _start\n_start: call foo@PLT\ncall b\nret");
        let body = |name: &str, flags: &str| {
            f.assemble(
                &format!("{name}.o"),
                &format!(
                    ".section .text.{name},\"{flags}\",@progbits\n.globl {name}\n.type {name},@function\n{name}: mov $3,%eax\nret\n.size {name},.-{name}"
                ),
            );
        };
        body("a", "axR");
        body("b", "axR");
        let words =
            "-pie --dynamic-linker=/ld.so --hash-style=both --gc-sections --icf=all start.o a.o b.o provider.so";
        let folded = f.verified(words);
        assert_eq!(validate_invocation(&f.capture(words), &folded).unwrap().folded, 1);
        body("b", "ax");
        let separate = f.verified(words);
        assert_eq!(validate_invocation(&f.capture(words), &separate).unwrap().folded, 0);
        f.contradiction(words, &folded);
    })
}

#[test]
fn hosted_icf_compares_the_pooled_literal_at_each_input_offset() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble("start.o", ".globl _start\n_start: call a\ncall b\ncall foo\nret");
        let twin = |name: &str, prefix: &str, literal: &str| {
            f.assemble(
                &format!("{name}.o"),
                &format!(
                    r#"
.section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}: lea .Lstr(%rip), %rax
ret
.size {name},.-{name}
.section .rodata.str1.1,"aMS",@progbits,1
.string "{prefix}"
.Lstr: .string "{literal}"
"#
                ),
            );
        };
        twin("a", "short", "shared literal");
        twin("b", "longer prefix", "shared literal");
        let words = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both --gc-sections --icf=all start.o a.o b.o libfoo.so";
        let image = f.verified(words);
        assert_eq!(validate_invocation(&f.capture(words), &image).unwrap().folded, 1);
        twin("b", "longer prefix", "second literal");
        let changed = validate_invocation(&f.capture(words), &image);
        assert!(matches!(&changed, Err(Error::Contradiction(s)) if s.contains("target class")), "{changed:?}");
    });
}

#[test]
fn hosted_icf_distinguishes_hidden_start_and_stop_references() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble(
            "start.o",
            ".globl _start\n_start: call a\ncall b\ncall foo\nret\n.section records,\"a\",@progbits\n.long 22",
        );
        let twin = |name: &str, boundary: &str| {
            f.assemble(
                &format!("{name}.o"),
                &format!(
                    ".section .text.{name},\"ax\",@progbits\n.globl {name}\n.type {name},@function\n.hidden {boundary}\n{name}: lea {boundary}(%rip), %rax\nret\n.size {name},.-{name}"
                ),
            );
        };
        twin("a", "__start_records");
        twin("b", "__start_records");
        let words = "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both --gc-sections --icf=all start.o a.o b.o libfoo.so";
        let image = f.verified(words);
        assert_eq!(validate_invocation(&f.capture(words), &image).unwrap().folded, 1);
        twin("b", "__stop_records");
        let changed = validate_invocation(&f.capture(words), &image);
        assert!(matches!(&changed, Err(Error::Contradiction(s)) if s.contains("target class")), "{changed:?}");
    });
}

#[test]
fn hosted_icf_checks_private_read_only_objects_and_their_shared_loader_pointer() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
        let dir = f.temp.path();
        fs::rename(dir.join("out"), dir.join("libfoo.so")).unwrap();
        // This pool item and a.o's ordinary data share a local name and size.
        // The table order alone cannot identify the folded constant.
        f.assemble(
            "start.o",
            r#"
.globl _start, method
_start: call a
lea stra(%rip),%rax
call b
call foo
ret
.type method,@function
method: ret
.size method,.-method
.section .rodata.cst4,"aM",@progbits,4
.type stra,@object
stra: .long 75
.size stra,.-stra
"#,
        );
        let twin = |n: &str, target: &str, marker: &str| {
            let source = format!(
                r#"
.section .text.{n},"ax",@progbits
.globl {n}
.type {n},@function
{n}: mov vt{n}@GOTPCREL(%rip),%rax
lea str{n}(%rip),%rdx
ret
.size {n},.-{n}
.section .data.rel.ro.vt{n},"aw",@progbits
.p2align 3
.globl vt{n}
.hidden vt{n}
.type vt{n},@object
vt{n}: .quad 0
.quad {target}
.size vt{n},.-vt{n}
.section .rodata.str{n},"a",@progbits
.type str{n},@object
str{n}: .long 42
.size str{n},.-str{n}
.addrsig
{marker}
.section .note.GNU-stack,"",@progbits
"#
            );
            f.assemble_clang(&format!("{n}.o"), &source);
        };
        twin("a", "method", "");
        twin("b", "method", "");
        let args = "-pie --dynamic-linker=/ld.so --hash-style=both --gc-sections --icf=all start.o a.o b.o libfoo.so";
        let image = f.verified(args);
        let checked = validate_invocation(&f.capture(args), &image).unwrap();
        assert_eq!((checked.folded, checked.fields, checked.dynamic_fields), (3, 10, 2));
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
        let table = section(b".data.rel.ro");
        let constant = section(b".rodata");
        let relocations = section(b".rela.dyn");
        assert_eq!((table.size, constant.size, relocations.size), (16, 8, 24));
        for at in [table.offset, table.offset + 8, constant.offset, relocations.offset, relocations.offset + 16] {
            let mut bad = image.clone();
            bad[at as usize] ^= 1;
            f.contradiction(args, &bad);
        }
        twin("b", "_start", "");
        f.contradiction(args, &image);
        // --icf=all still respects address significance for read-only data.
        twin("b", "method", ".addrsig_sym vtb");
        f.contradiction(args, &image);
        let distinct = f.verified(args);
        assert_eq!(validate_invocation(&f.capture(args), &distinct).unwrap().folded, 1);
    })
}

#[test]
fn hosted_icf_checks_anonymous_jump_tables_referring_back_to_the_folded_code() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
        let dir = f.temp.path();
        fs::rename(dir.join("out"), dir.join("libfoo.so")).unwrap();
        f.assemble("start.o", ".globl _start\n_start: call a\ncall middle\ncall b\ncall foo\nret");
        // The first body must stay before middle and inherit b's stronger alignment.
        f.assemble("middle.o", ".globl middle\nmiddle: nop\nret");
        let table = |n: &str, target: &str| {
            let align = if n == "b" { 5 } else { 0 };
            f.assemble_clang(
                &format!("{n}.o"),
                &format!(
                    r#"
.section .text.{n},"ax",@progbits
.p2align {align}
.globl {n}
.type {n},@function
{n}: lea .Ljt(%rip),%rax
.Lret: ret
.size {n},.-{n}
.section .rodata.jt{n},"a",@progbits
.p2align 2
.Ljt: .long .Lret-.Ljt
.long {target}-.Ljt
.addrsig
.section .note.GNU-stack,"",@progbits
"#
                ),
            );
        };
        table("a", ".Lret");
        table("b", ".Lret");
        let args =
            "-pie --dynamic-linker=/ld.so --hash-style=both --gc-sections --icf=all start.o a.o middle.o b.o libfoo.so";
        let image = f.verified(args);
        assert_eq!(validate_invocation(&f.capture(args), &image).unwrap().folded, 2);
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        let data = out.sections.iter().find(|s| s.name == b".rodata").unwrap();
        assert_eq!(data.size, 8);
        let address = |name: &[u8]| out.symbols.iter().find(|s| s.name == name).unwrap().value;
        assert_eq!(address(b"a") % 32, 0);
        assert!(address(b"a") < address(b"middle"));
        let mut changed = image.clone();
        changed[data.offset as usize + 4] ^= 1;
        f.contradiction(args, &changed);
        table("b", "b");
        f.contradiction(args, &image);
    })
}

#[test]
fn hosted_icf_checks_anonymous_data_referenced_by_a_relro_table_and_code() {
    both(|f| {
        if f.driver != "ld.lld" {
            return;
        }
        f.assemble("provider.o", ".globl foo\n.type foo,@function\nfoo: ret\n.size foo,.-foo");
        f.verified("-shared --hash-style=both -soname libfoo.so provider.o");
        let dir = f.temp.path();
        fs::rename(dir.join("out"), dir.join("libfoo.so")).unwrap();
        f.assemble("start.o", ".globl _start\n_start: call a\ncall b\ncall foo\nret");
        let record = |n: &str, access: &str, byte: u8| {
            f.assemble_clang(
                &format!("{n}.o"),
                &format!(
                    r#"
.section .text.{n},"ax",@progbits
.globl {n}
.type {n},@function
{n}: lea {access}(%rip),%rax
ret
.size {n},.-{n}
.section .data.rel.ro.entries,"aw",@progbits
.p2align 3
.type entries,@object
entries: .quad .Ldata
.size entries,.-entries
.section .rodata,"a",@progbits
.Ldata: .byte 0,0,{byte},0,0
.addrsig
.section .note.GNU-stack,"",@progbits
"#
                ),
            );
        };
        record("a", "entries", 1);
        record("b", ".Ldata", 1);
        let args = "-pie --dynamic-linker=/ld.so --hash-style=both --gc-sections --icf=all start.o a.o b.o libfoo.so";
        let image = f.verified(args);
        assert_eq!(validate_invocation(&f.capture(args), &image).unwrap().folded, 1);
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
        assert_eq!(section(b".rodata").size, 5);
        for at in [section(b".rodata").offset + 2, section(b".data.rel.ro").offset, section(b".rela.dyn").offset + 16] {
            let mut wrong = image.clone();
            wrong[at as usize] ^= 1;
            f.contradiction(args, &wrong);
        }
        record("b", ".Ldata", 2);
        f.contradiction(args, &image);
    })
}

#[test]
fn size32_uses_the_requested_drivers_range() {
    both(|f| {
        f.assemble("object.o", ".data\n.globl x\n.type x,@object\nx: .zero 8\n.size x,8");
        let addend = if f.driver == "ld.bfd" { "0xfffffff7" } else { "-9" };
        f.assemble("size.o", &format!(".data\n.long x@SIZE + {addend}"));
        let words = "-static start.o object.o size.o";
        let image = f.verified(words);
        // The same bits represent UINT32_MAX in GNU mode and -1 in LLD mode.
        // Reversing the addend makes the result out of range, even though
        // truncation would leave every output byte unchanged.
        let other = if f.driver == "ld.bfd" { "-9" } else { "0xfffffff7" };
        f.assemble("size.o", &format!(".data\n.long x@SIZE + {other}"));
        f.contradiction(words, &image);
    });
}

#[test]
fn large_model_fields_check_every_slot_and_offset() {
    both(|f| {
        f.assemble(
            "large.o",
            r#"
.globl _start
_start: ret
.long _GLOBAL_OFFSET_TABLE_ - .
.quad _GLOBAL_OFFSET_TABLE_ - . + 5
.quad target@GOTOFF-1
.quad target@PLTOFF+2
.long target@GOT
.quad target@GOT+1
.quad decoy@GOTPLT-1
.quad target@GOTPCREL+3"#,
        );
        f.assemble("body.o", ".globl target,decoy\ntarget: ret\ndecoy: ret");
        for flags in [
            "-static",
            "-static --gc-sections",
            "-static --strip-all",
            "-pie",
            "-pie --gc-sections",
            "-pie --strip-all",
            "-pie -z pack-relative-relocs",
        ] {
            let words = format!("{flags} large.o body.o");
            let image = f.verified(&words);
            let elf = bald_validate_elf::parse(&image).or_else(|_| bald_validate_elf::parse_pie(&image)).unwrap();
            let offset = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
            let text = offset(b".text");
            let got = offset(b".got");
            for at in [1, 5, 13, 21, 29, 33, 41, 49].map(|n| text + n).into_iter().chain([got, got + 8]) {
                let mut wrong = image.clone();
                wrong[at] ^= 1;
                f.contradiction(&words, &wrong);
            }
            if flags.starts_with("-pie") {
                let mut wrong = image.clone();
                wrong[offset(b".got.plt")] ^= 1;
                f.contradiction(&words, &wrong);
                let mut wrong = image.clone();
                wrong[text + 33] ^= 8; // select the other aligned slot
                f.contradiction(&words, &wrong);
                let mut wrong = image.clone();
                if flags.contains("pack-relative") {
                    wrong[offset(b".relr.dyn")] ^= 8;
                } else {
                    wrong[offset(b".rela.dyn") + 16] ^= 1;
                    f.contradiction(&words, &wrong);
                    wrong[got] ^= 1; // even matching loader and file words must resolve to the input
                }
                f.contradiction(&words, &wrong);
            }
        }
    });
}

#[test]
fn final_relaxation_switch_controls_static_got_loads() {
    both(|f| {
        f.assemble("load.o", ".globl _start\n_start: mov target@GOTPCREL(%rip),%r13\nret");
        f.assemble("definition.o", ".globl target\ntarget: ret");
        let keep = "-static --relax --no-relax load.o definition.o";
        let relax = "-static --no-relax --relax load.o definition.o";
        let unrelaxed = f.verified(keep);
        let relaxed = f.verified(relax);
        assert_ne!(unrelaxed, relaxed);
        let result = validate_invocation(&f.capture(keep), &relaxed);
        assert!(matches!(&result, Err(Error::Contradiction(s)) if s.contains("--no-relax")), "{result:?}");
    });
}

#[test]
fn narrow_static_fields_check_ranges_and_every_adjacent_byte() {
    both(|f| {
        f.assemble("targets.o", ".globl small,near\n.set small, 7\nnear: ret");
        let addend = if f.driver == "ld.bfd" { -263 } else { -135 };
        let source = |addend| {
            format!(
                ".globl _start\n_start: ret\n.byte small{addend:+}\n.word small+65528\n.byte near-.\n.word near-.-3"
            )
        };
        f.assemble("fields.o", &source(addend));
        let words = "-static --gc-sections fields.o targets.o";
        let image = f.verified(words);
        let elf = bald_validate_elf::parse(&image).unwrap();
        let text = elf.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
        for i in 1..=6 {
            let mut wrong = image.clone();
            wrong[text + i] ^= 1;
            f.contradiction(words, &wrong);
        }
        f.assemble("fields.o", &source(addend - 256));
        f.contradiction(words, &image);
    });
}

#[test]
fn definition_sizes_and_module_offsets_follow_the_winner() {
    both(|f| {
        f.assemble(
            "tls.o",
            ".section .tdata,\"awT\",@progbits\n.quad 0\n.globl x\n.type x,@tls_object\nx: .quad 5\n.size x,8",
        );
        f.assemble("use.o", ".globl _start\n.type x,@tls_object\n_start: ret\n.long x@SIZE+1\n.quad x@SIZE-2\n.quad x@DTPOFF+3\n.data\n.quad x@DTPOFF-5");
        for words in ["-static use.o tls.o", "-pie use.o tls.o"] {
            let image = f.verified(words);
            let elf = bald_validate_elf::parse(&image).or_else(|_| bald_validate_elf::parse_pie(&image)).unwrap();
            let offset = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
            for at in [1, 5, 13, 20].map(|i| offset(b".text") + i).into_iter().chain([offset(b".data")]) {
                let mut wrong = image.clone();
                wrong[at] ^= 1;
                f.contradiction(words, &wrong);
            }
        }
        f.assemble("size.o", ".globl _start\n.weak absent\n_start: ret\n.long absent@SIZE+3\n.quad absent@SIZE+7\n.long resolve@SIZE\n.quad resolve@SIZE+2");
        f.assemble(
            "resolver.o",
            ".globl resolve\n.type resolve,@gnu_indirect_function\nresolve: nop\nret\n.size resolve,.-resolve",
        );
        let words = "-static size.o resolver.o";
        let image = f.verified(words);
        let elf = bald_validate_elf::parse(&image).or_else(|_| bald_validate_elf::parse_pie(&image)).unwrap();
        let start = elf.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
        for at in [1, 5, 13, 17] {
            let mut wrong = image.clone();
            wrong[start + at] ^= 1;
            f.contradiction(words, &wrong);
        }
    });
}

#[test]
fn large_offsets_use_the_selected_dynamic_slot() {
    both(|f| {
        f.assemble("foo.o", ".data\n.globl foo\n.type foo,@object\nfoo: .quad 42\n.size foo,8");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        let src = ".globl _start\n.type _start,@function\n_start: ret\n.long foo@GOT\n.quad foo@GOT+1\n.quad foo@GOTPCREL-3\n.quad foo@GOTPLT\n.size _start,.-_start";
        f.assemble("ref.o", src);
        f.assemble("shared.o", &src.replace("_start", "reference"));
        for words in [
            "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both ref.o libfoo.so",
            "-shared --hash-style=both -soname libref.so shared.o libfoo.so",
            "-shared --hash-style=both -soname libref.so shared.o foo.o",
        ] {
            let image = f.verified(words);
            let out = bald_validate_elf::parse_pie(&image).unwrap();
            let offset = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
            for at in [1, 5, 13, 21].map(|i| offset(b".text") + i).into_iter().chain([offset(b".rela.dyn") + 12]) {
                let mut wrong = image.clone();
                wrong[at] ^= 1;
                f.contradiction(words, &wrong);
            }
        }
    });
}

// GNU as releases before APX lack the relocation names. Change only
// r_type, keeping the assembler's offset, symbol and signed addend.
#[test]
fn extended_got_and_descriptor_fields_preserve_instruction_boundaries() {
    both(|f| {
        for kind in 44u32..=51 {
            let descriptor = matches!(kind, 45 | 48 | 51);
            let pointer = matches!(kind, 46 | 49);
            let prefix = match kind {
                44 => "0xd5,0x48",
                45 => "0xd5,8",
                46..=48 => "0x66,0x66,0x48",
                _ => "0x62,0xf4,0xfc,0x08",
            };
            let opcode = if descriptor { 0x8d } else { 0x8b };
            let end = if descriptor { ".reloc .,R_X86_64_TLSDESC_CALL,x\n.byte 0xff,0x10" } else { "" };
            let definition = if pointer {
                ".data\n.type x,@object"
            } else {
                ".section .tdata,\"awT\",@progbits\n.type x,@tls_object"
            };
            let entry = if matches!(kind, 47 | 48 | 50 | 51) { "entry" } else { "_start" };
            let src = format!(
                ".globl _GLOBAL_OFFSET_TABLE_\n.globl {entry}\n.type {entry},@function\n{entry}: .byte {prefix},{opcode},5\n.long x-. -4\n{end}\nret\n.size {entry},.-{entry}\n{definition}\n.globl x\nx: .quad 1\n.size x,8\n"
            );
            f.assemble("ext.o", &src);
            let path = f.temp.path().join("ext.o");
            let mut bytes = fs::read(&path).unwrap();
            let elf = bald_validate_elf::parse(&bytes).unwrap();
            let at = elf.sections.iter().find(|s| s.name == b".rela.text").unwrap().offset as usize + 8;
            bytes[at..at + 4].copy_from_slice(&kind.to_le_bytes());
            fs::write(path, bytes).unwrap();
            let words =
                if entry == "entry" { "-shared --hash-style=both -soname libext.so ext.o" } else { "-static ext.o" };
            let image = f.verified(words);
            let out = bald_validate_elf::parse(&image).or_else(|_| bald_validate_elf::parse_pie(&image)).unwrap();
            let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
            for at in 0..text.size as usize {
                let mut wrong = image.clone();
                wrong[text.offset as usize + at] ^= 1;
                f.contradiction(words, &wrong);
            }
        }
    });
}

#[test]
fn shared_local_offsets_sizes_and_rebases_use_the_definition() {
    both(|f| {
        f.assemble(
            "ref.o",
            r#"
.globl reference
.type reference,@function
reference: ret
.long _GLOBAL_OFFSET_TABLE_ - .
.quad _GLOBAL_OFFSET_TABLE_ - . + 5
.quad target@GOTOFF-1
.quad target@PLTOFF+2
.long target@GOT
.quad target@GOT+1
.quad target@GOTPLT-1
.quad target@GOTPCREL+3
.long target@SIZE+1
.quad target@SIZE-1
.byte target-.
.word target-.
.size reference,.-reference
.hidden target
.type target,@function
target: ret
.size target,.-target"#,
        );
        let words = "-shared --hash-style=both -soname libref.so ref.o";
        let image = f.verified(words);
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        let offset = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
        for at in [1, 5, 13, 21, 29, 33, 41, 49, 57, 61, 69, 70]
            .map(|i| offset(b".text") + i)
            .into_iter()
            .chain([offset(b".got"), offset(b".rela.dyn") + 16])
        {
            let mut wrong = image.clone();
            wrong[at] ^= 1;
            f.contradiction(words, &wrong);
        }
    });
}

#[test]
fn imported_sizes_keep_the_loader_width_symbol_and_addend() {
    both(|f| {
        f.assemble("foo.o", ".data\n.globl foo\n.type foo,@object\nfoo: .quad 42\n.size foo,8");
        f.verified("-shared --hash-style=both -soname libfoo.so foo.o");
        fs::rename(f.temp.path().join("out"), f.temp.path().join("libfoo.so")).unwrap();
        f.assemble("ref.o", ".globl _start\n_start: ret\n.data\n.long foo@SIZE+1\n.quad foo@SIZE-1");
        f.assemble("dso.o", ".globl reference\n.type reference,@function\nreference: ret\n.size reference,.-reference\n.data\n.long foo@SIZE+1\n.quad foo@SIZE-1");
        for words in [
            "-pie --dynamic-linker=/lib64/ld-linux-x86-64.so.2 --hash-style=both ref.o libfoo.so",
            "-shared --hash-style=both -soname libref.so dso.o libfoo.so",
            "-shared --hash-style=both -soname libref.so dso.o foo.o",
        ] {
            let image = f.verified(words);
            let out = bald_validate_elf::parse_pie(&image).unwrap();
            let offset = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
            for at in [0, 8, 12, 16, 24, 32, 36, 40]
                .map(|i| offset(b".rela.dyn") + i)
                .into_iter()
                .chain([offset(b".data"), offset(b".data") + 11])
            {
                let mut wrong = image.clone();
                wrong[at] ^= 1;
                f.contradiction(words, &wrong);
            }
        }
    });
}

#[test]
fn standalone_pie_relaxation_requires_a_live_rebased_slot_when_disabled() {
    both(|f| {
        f.assemble("load.o", ".globl _start\n_start: mov target@GOTPCREL(%rip),%r13\nret");
        f.assemble("definition.o", ".globl target\ntarget: ret");
        let keep = "-pie --relax --no-relax load.o definition.o";
        let relax = "-pie --no-relax --relax load.o definition.o";
        let unrelaxed = f.verified(keep);
        let relaxed = f.verified(relax);
        assert_ne!(unrelaxed, relaxed);
        f.contradiction(keep, &relaxed);
    });
}

#[test]
fn text_only_script_with_empty_writable_sections_has_an_rx_load() {
    both(|f| {
        fs::write(f.temp.path().join("text.ld"), "SECTIONS { . = 0x400000; .text : { *(.text) } }").unwrap();
        f.assemble("main.o", ".globl _start\n_start: ret\ncall target");
        f.assemble("target.o", ".globl target\ntarget: ret");
        let image = f.verified("-static -T text.ld main.o target.o");
        let out = bald_validate_elf::parse(&image).unwrap();
        let load = out.segments.iter().find(|p| p.kind == 1 && p.flags & 1 != 0).unwrap();
        assert_eq!(load.flags, 5);
    });
}

#[test]
fn shared_dtpoff64_is_relative_to_the_template() {
    both(|f| {
        f.assemble("local.o", ".section .tdata,\"awT\",@progbits\n.quad 0\n.type x,@tls_object\nx: .quad 7\n.size x,8\n.text\n.globl read\n.type read,@function\nread: ret\n.quad x@DTPOFF+5\n.size read,.-read");
        let words = "-shared --hash-style=both -soname liblocal.so local.o";
        let mut image = f.verified(words);
        let out = bald_validate_elf::parse_pie(&image).unwrap();
        let at = out.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize + 1;
        assert_eq!(image[at..at + 8], 13u64.to_le_bytes());
        image[at] ^= 1;
        f.contradiction(words, &image);
    });
}

#[test]
fn incremental_no_relax_without_unwind_inputs_checks_slots_and_padding() {
    both(|f| {
        f.assemble("load.o", ".globl _start\n_start: ret\nmov target@GOTPCREL(%rip),%rax");
        f.assemble("target.o", ".globl target\n.type target,@function\ntarget: ret\n.size target,.-target");
        let words = "-static --incremental --no-relax --eh-frame-hdr load.o target.o";
        let image = f.verified(words);
        let out = bald_validate_elf::parse(&image).unwrap();
        assert!(!out.sections.iter().any(|s| s.name == b".eh_frame_hdr"));
        let offset = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
        for at in [offset(b".got"), offset(b".text") + 8, offset(b".text") + 65] {
            let mut wrong = image.clone();
            wrong[at] ^= 1;
            f.contradiction(words, &wrong);
        }
    });
}

#[test]
fn embedded_dwarf_checks_relocated_values_even_after_valid_recompression() {
    both(|f| {
        let source = r#".globl _start
_start: nop
ret
.section .debug_info,"",@progbits
.quad _start+1
.long .debug_info+4
.long .debug_str+2
.zero 4096
.section .debug_str,"MS",@progbits,1
.asciz "alphabet"
.asciz "other"
"#;
        for words in ["-static debug.o", "-static --compress-debug-sections=zlib debug.o"] {
            f.assemble("debug.o", source);
            let original = f.verified(words);
            for (from, to) in
                [("_start+1", "_start+0"), ("debug_info+4", "debug_info+8"), ("debug_str+2", "debug_str+3")]
            {
                f.assemble("debug.o", &source.replace(from, to));
                let altered = f.verified(words);
                f.contradiction(words, &original);
                f.assemble("debug.o", source);
                f.contradiction(words, &altered);
            }
        }
    });
}

#[test]
fn debug_relocations_follow_gc_winners_and_tls_offsets() {
    both(|f| {
        let source = r#".globl _start
_start: ret
.section .text.dead,"ax"
dead: nop
ret
.section .debug_info,"",@progbits
.quad _start, dead+1
.long value@dtpoff
.quad value@dtpoff
.section .debug_ranges,"",@progbits
.quad dead, dead+1
.section .tdata,"awT",@progbits
.quad 0
.type value,@tls_object
value: .quad 1
"#;
        f.assemble("debug.o", source);
        for words in ["-static debug.o", "-static --gc-sections debug.o"] {
            let image = f.verified(words);
            let out = bald_validate_elf::parse(&image).unwrap();
            for (name, offsets) in [(".debug_info", &[0, 8, 16, 20][..]), (".debug_ranges", &[0, 8][..])] {
                let section = out.sections.iter().find(|s| s.name == name.as_bytes()).unwrap();
                for off in offsets {
                    let mut bad = image.clone();
                    bad[section.offset as usize + off] ^= 1;
                    f.contradiction(words, &bad);
                }
            }
        }
    });
}

#[test]
fn compressed_debug_keeps_sections_that_would_grow() {
    both(|f| {
        // With the ELF header, a 42-byte run of zeros fits with the Rust
        // encoder but grows with libzstd level 1. Check both raw and
        // compressed sections on the actual build of the linker.
        f.assemble(
            "main.o",
            ".globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.zero 42\n\
             .section .debug_str,\"\",@progbits\n.zero 13\n\
             .section .debug_line,\"\",@progbits\n.zero 4096",
        );
        let flags = "-static --compress-debug-sections=zstd main.o";
        f.verified(flags);
        let raw = f.verified("-static main.o");
        f.contradiction(flags, &raw);
    });
}

#[test]
fn compressed_debug_across_link_modes_and_codecs() {
    both(|f| {
        f.assemble(
            "main.o",
            ".globl _start\n_start: ret\n.section .debug_info,\"\",@progbits\n.quad _start\n.zero 530000",
        );
        for mode in ["-static --incremental", "-pie", "-pie --incremental", "-static --incremental --eh-frame-hdr"] {
            for codec in ["zlib", "zstd"] {
                let words = format!("{mode} --compress-debug-sections={codec} main.o");
                let image = f.verified(&words);
                let out = if mode.starts_with("-pie") {
                    bald_validate_elf::parse_dynamic_debug(&image, true)
                } else {
                    bald_validate_elf::parse_companion(&image)
                }
                .unwrap();
                let info = out.sections.iter().find(|s| s.name == b".debug_info").unwrap();
                assert_eq!(info.flags, 0x800);
                let mut bad = image.clone();
                bad[(info.offset + info.size - 1) as usize] ^= 1;
                f.contradiction(&words, &bad);
                f.contradiction(&format!("{words} --compress-debug-sections=none"), &image);
                let other = if codec == "zlib" { "zstd" } else { "zlib" };
                f.contradiction(&format!("{words} --compress-debug-sections={other}"), &image);
            }
        }
        f.verified("-static --compress-debug-sections=zstd --compress-debug-sections none main.o");
        f.verified("-static --strip-all --compress-debug-sections=zlib main.o");
        if f.driver == "ld.bfd" {
            f.verified("-static --compress-debug-sections=ZLIB-GABI main.o");
        }
    });
}

#[test]
fn shared_library_dwarf_uses_the_selected_export() {
    both(|f| {
        let body = ".globl f\n.type f,@function\nf: nop\nret\n.size f,.-f\n.section .debug_info,\"\",@progbits\n.quad f\n.zero 4096";
        for codec in ["zlib", "zstd"] {
            let words = format!("-shared --hash-style=both -soname libf.so --compress-debug-sections={codec} lib.o");
            f.assemble("lib.o", body);
            let image = f.verified(&words);
            f.assemble("lib.o", &body.replace(".quad f", ".quad f+1"));
            f.contradiction(&words, &image);
        }
    });
}

#[test]
fn script_selectors_own_inputs_once_and_order_their_contributions() {
    both(|f| {
        f.assemble(
            "main.o",
            r#".globl _start
_start: .byte 0x11
.section .text.c,"ax"
.byte 0x33
.section .text.a,"ax"
.byte 0x22
.section .text.hot,"ax"
.byte 0x44"#,
        );
        let path = f.temp.path().join("rules.ld");
        let words = "-static -T rules.ld main.o";
        let mut original: Option<Vec<u8>> = None;
        for (body, expected) in [
            ("*(.text.a .text .text.*)", [0x11, 0x33, 0x22, 0x44]),
            ("*(.text.a) *(.text*)", [0x22, 0x11, 0x33, 0x44]),
            ("*(SORT_BY_NAME(.text*))", [0x11, 0x22, 0x33, 0x44]),
            ("*(.text.?) *(.text*)", [0x33, 0x22, 0x11, 0x44]),
            ("*(.text.[a-c]) *(.text*)", [0x33, 0x22, 0x11, 0x44]),
            ("*(.text.h*) *(.te*t*)", [0x44, 0x11, 0x33, 0x22]),
            ("*(.text.*)", [0x33, 0x22, 0x44, 0x11]),
        ] {
            fs::write(&path, format!("SECTIONS {{ . = 0x400000; .text : {{ {body} }} }}")).unwrap();
            let image = f.verified(words);
            let out = bald_validate_elf::parse(&image).unwrap();
            let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
            assert_eq!(text.data, expected);
            if let Some(bytes) = &original {
                f.contradiction(words, bytes);
            } else {
                original = Some(image);
            }
        }
    })
}

#[test]
fn script_matches_files_and_separate_outputs_before_assigning_orphans() {
    both(|f| {
        f.assemble("first.o", ".globl _start\n_start: call other\n.section .text.extra,\"ax\"\n.byte 0x7a");
        f.assemble("second.o", ".globl other\nother: ret\n.section .text.tail,\"ax\"\n.byte 0xa7");
        let path = f.temp.path().join("files.ld");
        let script = "SECTIONS { . = 0x400000; .early : { sec*.o(.text) } .text : { *(.text) } }";
        fs::write(&path, script).unwrap();
        let words = "-static -T files.ld first.o second.o";
        let image = f.verified(words);
        let out = bald_validate_elf::parse(&image).unwrap();
        for name in [".text", ".early", ".text.extra", ".text.tail"] {
            let s = out.sections.iter().find(|s| s.name == name.as_bytes()).unwrap();
            let mut bad = image.clone();
            bad[s.offset as usize] ^= 1;
            f.contradiction(words, &bad);
        }
        fs::write(path, script.replace("sec*.o", "first.o")).unwrap();
        f.contradiction(words, &image);
    })
}

#[test]
fn script_alignment_and_keep_affect_gc_and_padding() {
    both(|f| {
        f.assemble("main.o", ".globl _start\n_start: nop\n.section .text.live,\"ax\"\n.balign 16\nret\n.section .text.dead,\"ax\"\n.byte 0x42");
        let path = f.temp.path().join("keep.ld");
        let words = "-static -e _start --gc-sections -T keep.ld main.o";
        let script = "SECTIONS { . = 0x400000; .text : { *(.text) KEEP(*(.text.live)) *(.text*) } }";
        fs::write(&path, script).unwrap();
        let image = f.verified(words);
        let out = bald_validate_elf::parse(&image).unwrap();
        let text = out.sections.iter().find(|s| s.name == b".text").unwrap();
        assert_eq!(text.size, 17);
        let mut bad = image.clone();
        bad[text.offset as usize + 4] ^= 1;
        f.contradiction(words, &bad);
        fs::write(&path, script.replace("KEEP(*(.text.live))", "")).unwrap();
        f.contradiction(words, &image);
        f.verified(words);
        fs::write(&path, "SECTIONS { . = 0x400000; .text : { KEEP(*(SORT_BY_ALIGNMENT(.text*))) } }").unwrap();
        let sorted = f.verified(words);
        let out = bald_validate_elf::parse(&sorted).unwrap();
        assert_eq!(out.sections.iter().find(|s| s.name == b".text").unwrap().data, &[0xc3, 0x90, 0x42]);
    })
}

#[test]
fn script_places_code_and_bss_orphans_and_checks_the_entry() {
    both(|f| {
        f.assemble(
            "mixed.o",
            r#".globl _start
nop
_start: .quad y
.section .text.extra,"ax"
ret
.section .rodata.val,"a"
.byte 0x21
.section .data.x,"aw"
.quad _start
.section .bss.y,"aw",@nobits
.balign 8
y: .zero 9"#,
        );
        let path = f.temp.path().join("layout.ld");
        let script = "SECTIONS { . = 0x400000; .text : { *(.text) }
            . = ALIGN(0x1000); .rodata : { *(.rodata*) }
            . = ALIGN(0x1000); .data : { *(.data*) } }";
        let words = "-static -T layout.ld mixed.o";
        for explicit in [false, true] {
            let entry = if explicit { "ENTRY(_start)" } else { "" };
            fs::write(&path, format!("{entry} {script}")).unwrap();
            let image = f.verified(words);
            let out = bald_validate_elf::parse(&image).unwrap();
            assert_eq!(out.entry, 0x400000 + u64::from(explicit || f.driver == "ld.lld"));
            assert_eq!(out.sections.iter().find(|s| s.name == b".text.extra").unwrap().addr, 0x400009);
            assert_eq!(out.sections.iter().find(|s| s.name == b".bss.y").unwrap().addr, 0x402008);
            let mut bad = image.clone();
            bad[24] ^= 1;
            f.contradiction(words, &bad);
            fs::write(&path, script.replace("0x1000", "0x2000")).unwrap();
            f.contradiction(words, &image);
        }
    })
}

#[test]
fn script_gc_checks_implicit_roots_and_fileless_loads() {
    both(|f| {
        f.assemble("main.o", ".globl _start\n_start: .quad y\n.section .rodata.x,\"a\"\n.byte 17\n.bss\ny: .zero 8");
        let path = f.temp.path().join("gc.ld");
        let words = "-static --gc-sections -T gc.ld main.o";
        for entry in ["", "ENTRY(_start)"] {
            let script = format!(
                "{entry} SECTIONS {{ . = 0x400000; .code : {{ *(.text*) }}
                    . = 0x401000; .rodata : {{ KEEP(*(.rodata.*)) }}
                    . = 0x402000; .bss : {{ *(.bss*) }} }}"
            );
            fs::write(&path, script).unwrap();
            let image = f.verified(words);
            let out = bald_validate_elf::parse(&image).unwrap();
            let live = !entry.is_empty() || f.driver == "ld.lld";
            assert_eq!(out.entry, if live { 0x400000 } else { 0 });
            assert_eq!(out.sections.iter().any(|s| s.name == b".code" && s.size > 0), live);
            if live {
                let idx = out.segments.iter().position(|p| p.kind == 1 && p.filesz == 0 && p.memsz == 8).unwrap();
                let mut bad = image.clone();
                bad[out.phoff as usize + 56 * idx + 32] = 1;
                f.contradiction(words, &bad);
            }
        }
    })
}

#[test]
fn dwarf_names_pooled_and_dropped_strings_unresolved_names_and_empty_sections() {
    // Firefox and ClickHouse debug: DWARF fields into merged strings, into a
    // string section collection drops, to a name nothing regular defines
    // (S is 0), and an empty debug section that LLD keeps.
    let body = r#".globl f
.type f,@function
f: lea .Lkept(%rip), %rax
ret
.size f,.-f
.section .rodata.str1.1,"aMS",@progbits,1
.Lkept: .asciz "kept"
.section .rodata.dropped,"aMS",@progbits,1
.Ldropped: .asciz "dropped"
.section .debug_pubnames,"",@progbits
.section .debug_info,"",@progbits
.quad .Lkept
.quad .Ldropped
.quad elsewhere
.zero 4096"#;
    both(|f| {
        let words = "-shared --gc-sections --hash-style=both -soname libf.so lib.o";
        f.assemble("lib.o", body);
        let image = f.verified(words);
        f.assemble("lib.o", &body.replace(".quad elsewhere", ".quad f"));
        f.contradiction(words, &image);
        f.assemble("lib.o", &body.replace(".quad .Lkept", ".quad .Lkept+1"));
        f.contradiction(words, &image);
    });
}

#[test]
fn gc_debug_imports_follow_the_driver_and_retained_fields() {
    both(|f| {
        let words = "-shared --gc-sections --hash-style=both -soname libf.so a.o b.o";
        let assemble = |reference: &str, declaration: &str| {
            f.assemble(
                "a.o",
                &format!(
                    "{declaration}\n.globl f\n.type f,@function\nf: ret\n.size f,.-f\n.weak optional\n\
                     .section .debug_info,\"\",@progbits\n.quad {reference}\n.quad optional\n.quad g\n.zero 4096"
                ),
            );
            f.assemble(
                "b.o",
                &format!(
                    "{declaration}\n.globl g\n.type g,@function\ng: ret\n.size g,.-g\n\
                     .section .debug_addr,\"\",@progbits\n.quad {reference}"
                ),
            );
        };
        assemble("elsewhere", "");
        let kept = f.verified(words);
        let elf = bald_validate_elf::parse_dynamic_debug(&kept, true).unwrap();
        let debug = elf.sections.iter().find(|s| s.name == b".debug_info").unwrap();
        let mut wrong = kept.clone();
        // The definition in b.o supplies g's address, even with no runtime reference.
        wrong[debug.offset as usize + 16..][..8].fill(0);
        f.contradiction(words, &wrong);
        f.verified(&format!("--compress-debug-sections=zlib {words}"));
        let stripped = f.verified(&format!("--strip-all {words}"));
        for (image, imports) in [(&kept, f.driver == "ld.bfd"), (&stripped, false)] {
            let elf = bald_validate_elf::parse_dynamic_debug(image, true).unwrap();
            let symbols = elf.sections.iter().find(|s| s.name == b".dynsym").unwrap();
            // Null symbol, f, g and (GNU with retained DWARF only) elsewhere.
            assert_eq!(symbols.size, (3 + u64::from(imports)) * 24);
            if imports {
                for offset in [4, 5, 6, 8, 16] {
                    let mut wrong = image.clone();
                    wrong[symbols.offset as usize + 24 + offset] ^= 1;
                    f.contradiction(words, &wrong);
                }
            }
        }
        if f.driver == "ld.bfd" {
            // The DWARF input profile allows untyped external symbols only.
            for kind in ["function", "object"] {
                assemble("elsewhere", &format!(".type elsewhere,@{kind}"));
                assert!(matches!(validate_invocation(&f.capture(words), &kept), Err(Error::Unsupported(_))));
            }
            // The relocated words stay zero when the name changes.
            assemble("different", "");
            f.contradiction(words, &kept);
            assemble("0", "");
            let missing = f.verified(words);
            f.contradiction(words, &kept);
            assemble("elsewhere", "");
            f.contradiction(words, &missing);
        }
    });
}
