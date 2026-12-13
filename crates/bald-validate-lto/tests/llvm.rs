#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

//! Each link gets a fresh directory, including every saved compiler
//! intermediate. The test alone invokes compiler and linker tools.
use bald_validate::Error;
use bald_validate_lto::{Coverage, Mode, validate};
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn run(cwd: &Path, cmd: &mut Command) -> Vec<u8> {
    let out = cmd.current_dir(cwd).output().unwrap();
    assert!(out.status.success(), "{cmd:?} {out:?}");
    out.stdout
}

#[derive(Clone)]
struct Bundle {
    mode: Mode,
    entry: Vec<u8>,
    modules: [Vec<u8>; 2],
    resolution: Vec<u8>,
    generated: Vec<Vec<u8>>,
    image: Vec<u8>,
}

impl Bundle {
    fn link(mode: Mode, multiplier: u8) -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fs::write(
            dir.join("entry.s"),
            r#"
.text
.globl _start
.type _start,@function
_start:
  call root
  mov %eax,%edi
  mov $60,%eax
  syscall
.size _start,.-_start
.data
.quad root
.section .note.GNU-stack,"",@progbits
"#,
        )
        .unwrap();
        fs::write(
            dir.join("a.c"),
            r#"
extern int f(int);
__attribute__((weak)) int number(void) { return 7; }
int root(void) { return f(number()); }
"#,
        )
        .unwrap();
        fs::write(dir.join("b.c"), format!("int f(int x) {{return x*{multiplier};}}\nint number(void){{return 8;}}\n"))
            .unwrap();
        run(dir, Command::new("as").args(["--64", "-o", "entry.o", "entry.s"]));
        let flag = match mode {
            Mode::Full => "-flto=full",
            Mode::Thin => "-flto=thin",
        };
        run(
            dir,
            Command::new("clang").args([
                "-c",
                flag,
                "-O2",
                "-ffreestanding",
                "-fno-pic",
                "-fno-pie",
                "-fno-stack-protector",
                "-fno-asynchronous-unwind-tables",
                "-fno-unwind-tables",
                "a.c",
                "b.c",
            ]),
        );
        let read = |name: &str| fs::read(dir.join(name)).unwrap();
        let entry = read("entry.o");
        let modules = ["a.o", "b.o"].map(read);
        let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_LTO_LINKER") {
            let mut cmd = Command::new(fs::canonicalize(path).unwrap());
            cmd.arg0("ld.lld").args(["--no-fork", "--no-incremental", "--threads=1"]);
            cmd
        } else {
            Command::new("ld.lld")
        };
        run(
            dir,
            ld.args([
                "-static",
                "--build-id=none",
                "--save-temps",
                "-e",
                "_start",
                "-o",
                "out",
                "entry.o",
                "a.o",
                "b.o",
            ]),
        );
        assert_eq!(modules, ["a.o", "b.o"].map(read));
        assert_eq!(entry, read("entry.o"));
        let generated = match mode {
            Mode::Full => vec![read("out.lto.o")],
            Mode::Thin => {
                let imported = run(dir, Command::new("llvm-dis").args(["-o", "-", "a.o.3.import.bc"]));
                let imported = String::from_utf8(imported).unwrap();
                assert!(
                    imported
                        .lines()
                        .any(|line| line.starts_with("define available_externally") && line.contains("@f("))
                );
                assert!(imported.contains(&format!(", {multiplier}\n")));
                vec![read("out.lto.a.o"), read("out.lto.b.o")]
            }
        };
        Self { mode, entry, modules, resolution: read("out.resolution.txt"), generated, image: read("out") }
    }

    fn check(&self) -> Result<Coverage, Error> {
        validate(
            self.mode,
            &self.entry,
            &[("a.o", &self.modules[0]), ("b.o", &self.modules[1])],
            &self.resolution,
            &self.generated.iter().map(Vec::as_slice).collect::<Vec<_>>(),
            &self.image,
        )
    }

    fn reject(&self, why: &str) {
        let result = self.check();
        assert!(matches!(&result,Err(Error::Contradiction(msg)) if msg.contains(why)), "{result:?}");
    }
}

#[test]
fn full_and_thin_resolution_then_native_link() {
    for mode in [Mode::Full, Mode::Thin] {
        let first = Bundle::link(mode, 3);
        let coverage = first.check().unwrap();
        assert_eq!((coverage.modules, coverage.resolutions, coverage.prevailing), (2, 5, 3));
        assert_eq!(coverage.native_objects, if mode == Mode::Full { 1 } else { 2 });
        assert!(coverage.native.fields > 0);
        let mut changed = Bundle::link(mode, 5);
        changed.check().unwrap();
        // a.o itself is unchanged. The body imported from b.o changes
        // the generated code in a.o's backend output.
        assert_eq!(first.modules[0], changed.modules[0]);
        assert_ne!(first.generated[0], changed.generated[0]);
        changed.generated[0] = first.generated[0].clone();
        changed.reject("unrelocated byte");

        let resolution = String::from_utf8(first.resolution.clone()).unwrap();
        for bad in [
            resolution.replace("a.o,number,l", "a.o,number,pl").replace("b.o,number,pl", "b.o,number,l"),
            resolution.replace("root,plx", "root,pl"),
            resolution.replace("-r=a.o,f,l\n", ""),
            format!("{resolution}-r=b.o,f,pl\n"),
        ] {
            let mut fixture = first.clone();
            fixture.resolution = bad.into_bytes();
            fixture.reject("resolution");
        }
        // Change only the already-linked call displacement.
        let mut damaged = first.clone();
        let executable = bald_validate_elf::parse(&damaged.image).unwrap();
        let text = executable.sections.iter().find(|s| s.name == b".text").unwrap();
        let call = (text.offset + executable.entry - text.addr) as usize;
        assert_eq!(damaged.image[call], 0xe8);
        damaged.image[call + 1] ^= 1;
        damaged.reject("expected target");
        let mut order = first.clone();
        order.modules.swap(0, 1);
        order.reject("resolution");
        if mode == Mode::Thin {
            let mut wrong = first.clone();
            wrong.generated.swap(0, 1);
            wrong.reject("native definition");
        }
    }
}

#[test]
fn unsupported_bitcode_never_becomes_a_native_pass() {
    let mut bundle = Bundle::link(Mode::Thin, 3);
    let original = bundle.modules[0].clone();
    for at in [0, 4, 8, 32, 36, original.len() - 1] {
        bundle.modules[0] = original[..at].to_vec();
        assert!(matches!(bundle.check(), Err(Error::Unsupported(_))));
    }
    bundle.modules[0] = original.clone();
    // In v3 an ordinary weak function has no comdat and flags 0x2410.
    // Forging only the embedded table must disagree with the declaration.
    let marker = [255, 255, 255, 255, 0x10, 0x24, 0, 0];
    let word = original.windows(8).position(|w| w == marker).unwrap() + 4;
    bundle.modules[0][word] = 0;
    assert!(matches!(bundle.check(),Err(Error::Unsupported(s)) if s.contains("function flags")));
    bundle.modules[0] = original;
    bundle.mode = Mode::Full;
    bundle.generated.truncate(1);
    assert!(matches!(bundle.check(),Err(Error::Unsupported(s)) if s.contains("summary")));
}
