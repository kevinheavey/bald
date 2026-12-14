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
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else { return };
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
        assert!(capture(f.temp.path(), &f.args(words)).is_err());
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
