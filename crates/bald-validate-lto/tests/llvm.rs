#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

//! Each link gets a fresh directory, including every saved compiler
//! intermediate. The test alone invokes compiler and linker tools.
use bald_validate::{Error, Options};
use bald_validate_lto::{Coverage, Mode, Producer, Request, validate_with};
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
    modules: Vec<Vec<u8>>,
    post_import: Vec<Vec<u8>>,
    native: Options<'static>,
    producer: Producer,
    resolution: Vec<u8>,
    generated: Vec<Vec<u8>>,
    image: Vec<u8>,
}

const ENTRY: &str = r#"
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
"#;

impl Bundle {
    fn link(mode: Mode, multiplier: u8) -> Self {
        let first = r#"
extern int f(int);
__attribute__((weak)) int number(void) { return 7; }
int root(void) { return f(number()); }
"#;
        let second = format!("int f(int x) {{return x*{multiplier};}}\nint number(void){{return 8;}}\n");
        Self::capture(mode, ENTRY, &[first, &second], &["--build-id=none"], Options::default(), |dir| {
            if mode == Mode::Thin {
                let imported = run(dir, Command::new("llvm-dis").args(["-o", "-", "a.o.3.import.bc"]));
                let imported = String::from_utf8(imported).unwrap();
                assert!(
                    imported
                        .lines()
                        .any(|line| line.starts_with("define available_externally") && line.contains("@f("))
                );
                assert!(imported.contains(&format!(", {multiplier}\n")));
            }
        })
    }

    fn capture(
        mode: Mode,
        entry_source: &str,
        sources: &[&str],
        flags: &[&str],
        native: Options<'static>,
        inspect: impl FnOnce(&Path),
    ) -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fs::write(dir.join("entry.s"), entry_source).unwrap();
        let inputs = &["a.o", "b.o", "c.o"][..sources.len()];
        let files = &["a.c", "b.c", "c.c"][..sources.len()];
        for (file, src) in files.iter().zip(sources) {
            fs::write(dir.join(file), src).unwrap();
        }
        run(dir, Command::new("as").args(["--64", "-o", "entry.o", "entry.s"]));
        let flag = match mode {
            Mode::Full => "-flto=full",
            Mode::Thin => "-flto=thin",
        };
        run(
            dir,
            Command::new("clang")
                .args([
                    "-c",
                    flag,
                    "-O2",
                    "-ffreestanding",
                    "-fno-pic",
                    "-fno-pie",
                    "-fno-stack-protector",
                    "-fno-asynchronous-unwind-tables",
                    "-fno-unwind-tables",
                ])
                .args(files),
        );
        let read = |name: &str| fs::read(dir.join(name)).unwrap();
        let entry = read("entry.o");
        let read_inputs = || inputs.iter().map(|name| read(name)).collect::<Vec<_>>();
        let modules = read_inputs();
        let (mut ld, producer) = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_LTO_LINKER") {
            let mut cmd = Command::new(fs::canonicalize(path).unwrap());
            cmd.arg0("ld.lld").args(["--no-fork", "--no-incremental", "--threads=1"]);
            (cmd, Producer::Bald)
        } else {
            (Command::new("ld.lld"), Producer::Lld18)
        };
        run(dir, ld.args(flags).args(["-static", "--save-temps", "-e", "_start", "-o", "out", "entry.o"]).args(inputs));
        assert_eq!(modules, read_inputs());
        assert_eq!(entry, read("entry.o"));
        inspect(dir);
        let mut post_import = Vec::new();
        let generated = match mode {
            Mode::Full => vec![read("out.lto.o")],
            Mode::Thin => {
                post_import = inputs.iter().map(|name| read(&format!("{name}.3.import.bc"))).collect();
                inputs.iter().map(|name| read(&format!("out.lto.{name}"))).collect()
            }
        };
        Self {
            mode,
            entry,
            modules,
            producer,
            native,
            post_import,
            resolution: read("out.resolution.txt"),
            generated,
            image: read("out"),
        }
    }

    fn check(&self) -> Result<Coverage, Error> {
        let files = ["a.o", "b.o", "c.o"].into_iter().zip(self.modules.iter().map(Vec::as_slice)).collect::<Vec<_>>();
        let post = self.post_import.iter().map(Vec::as_slice).collect::<Vec<_>>();
        let request = Request {
            producer: self.producer,
            post_import: (self.mode == Mode::Thin).then_some(&post),
            native: self.native,
        };
        validate_with(
            request,
            self.mode,
            &self.entry,
            &files,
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
        assert_eq!(coverage.imports, (mode == Mode::Thin).then_some(1));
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Selected {
    First,
    Last,
    FirstWeak,
    Native,
}

fn compete(mode: Mode, winner: Selected) -> Bundle {
    let mut entry = ENTRY.replace(".quad root", ".quad root,number");
    if winner == Selected::Native {
        entry.push_str(
            "\n.text\n.globl number\n.type number,@function\nnumber: mov $17,%eax; ret\n.size number,.-number\n",
        );
    }
    let body = |owner, n| {
        let attr = if winner == owner { "" } else { "__attribute__((weak)) " };
        format!("{attr}int number(void) {{ return {n}; }}\n")
    };
    let sources = [
        "extern int number(void); int root(void) { return number()*3; }\n",
        &body(Selected::First, 7),
        &body(Selected::Last, 11),
    ];
    let exit = match winner {
        Selected::First | Selected::FirstWeak => 21,
        Selected::Last => 33,
        Selected::Native => 51,
    };
    Bundle::capture(mode, &entry, &sources, &["--build-id=none"], Options::default(), |dir| {
        assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(exit));
    })
}

#[test]
fn changing_prevailing_module_changes_the_unchanged_importer() {
    // All three bitcode files mention number. A native pointer forces
    // the chosen definition to survive in the compiler's native objects.
    let first = compete(Mode::Thin, Selected::First);
    let last = compete(Mode::Thin, Selected::Last);
    assert_eq!(first.modules[0], last.modules[0]);
    assert_ne!(first.post_import[0], last.post_import[0]);
    assert_ne!(first.generated[0], last.generated[0]);
    for link in [&first, &last] {
        let report = link.check().unwrap();
        assert_eq!((report.prevailing, report.imports), (2, Some(1)));
    }
    let mut stale = last.clone();
    stale.resolution.clone_from(&first.resolution);
    stale.reject("resolution");
    let mut stale = last.clone();
    stale.post_import[1].clone_from(&first.post_import[1]);
    stale.reject("post-import");
    let mut stale = last.clone();
    stale.generated[0].clone_from(&first.generated[0]);
    stale.reject("unrelocated byte");
    let mut stale = last.clone();
    stale.generated[1].clone_from(&first.generated[1]);
    stale.reject("native definition");
    let mut wrong_profile = first;
    wrong_profile.producer = match wrong_profile.producer {
        Producer::Bald => Producer::Lld18,
        Producer::Lld18 => Producer::Bald,
    };
    wrong_profile.reject("resolution");
}

#[test]
fn first_weak_and_native_override_are_distinct_decisions() {
    for mode in [Mode::Full, Mode::Thin] {
        let weak = compete(mode, Selected::FirstWeak);
        let native = compete(mode, Selected::Native);
        assert_eq!(weak.check().unwrap().prevailing, 2);
        assert_eq!(native.check().unwrap().prevailing, 1);
        assert_eq!(weak.modules, native.modules);
        let mut stale = native;
        stale.resolution.clone_from(&weak.resolution);
        stale.reject("resolution");
        let mut bad = weak.clone();
        let object = &mut bad.generated[usize::from(mode == Mode::Thin)];
        let obj = bald_validate_elf::parse(object).unwrap();
        let row = obj.symbols.iter().position(|s| s.name == b"number" && s.section != 0).unwrap();
        let table = obj.sections.iter().find(|s| s.name == b".symtab").unwrap();
        let at = table.offset as usize + 24 * row + 4;
        assert_eq!(object[at], 0x22);
        object[at] = 0x12;
        bad.reject("native definition");
        if mode == Mode::Thin {
            let strong = compete(mode, Selected::First);
            let mut stale = weak;
            stale.post_import[0].clone_from(&strong.post_import[0]);
            stale.reject("post-import");
        }
    }
}

#[test]
fn static_native_options_survive_the_compiler_boundary() {
    for mode in [Mode::Full, Mode::Thin] {
        let native = Options {
            gc_sections: true,
            stripped: true,
            build_id: "0x1234abcd".parse().unwrap(),
            ..Options::default()
        };
        let mut bundle = Bundle::capture(
            mode,
            ENTRY,
            &["int root(void) { return 3; }\n"],
            &["--gc-sections", "--strip-all", "--build-id=0x1234abcd"],
            native,
            |_| {},
        );
        assert!(bundle.check().unwrap().native.fields > 0);
        bundle.native.stripped = false;
        bundle.reject("strip mode");
        bundle.native.stripped = true;
        bundle.native.build_id = "0xdeadbeef".parse().unwrap();
        bundle.reject("build ID");
    }
}
