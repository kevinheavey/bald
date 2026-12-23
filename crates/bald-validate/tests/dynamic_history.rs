#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

//! Each edit starts a fresh linker process in the same directory. Check
//! every image against current inputs, regardless of which route succeeded.
//! Reuse stale bytes only to construct deliberately broken examples.
use bald_validate::{Coverage, Error, Options, validate_client_with_layout, validate_library};
use bald_validate_client::{Dependency, Request, Search};
use bald_validate_dynsym::{HashStyle::Both, Library, Request as ProviderRequest};
use bald_validate_elf::parse_pie;
use bald_validate_pie::Mode;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

const LOADER: &str = "/lib64/ld-linux-x86-64.so.2";

struct Harness<'a> {
    dir: &'a Path,
    linker: &'a Path,
    threads: &'static str,
}

impl Harness<'_> {
    fn assemble(&self, name: &str, src: &str) -> Vec<u8> {
        let file = format!("{name}.o");
        fs::write(self.dir.join("input.s"), format!("{src}\n.section .note.GNU-stack,\"\",@progbits\n")).unwrap();
        let status = Command::new("as").current_dir(self.dir).args(["--64", "-o", &file, "input.s"]).status().unwrap();
        assert!(status.success());
        fs::read(self.dir.join(file)).unwrap()
    }

    fn link(&self, name: &str, args: &[&str]) -> (Vec<u8>, &'static str) {
        let run = Command::new(self.linker)
            .arg0("ld.bfd")
            .current_dir(self.dir)
            .env_remove("BALD_CACHE")
            .args([
                "--no-fork",
                self.threads,
                "--incremental",
                "--build-id=none",
                "--stats",
                "--hash-style=both",
                "-o",
                name,
            ])
            .args(args)
            .output()
            .unwrap();
        assert!(run.status.success(), "{name}: {run:?}");
        let stderr = String::from_utf8(run.stderr).unwrap();
        let route = ["patch", "null", "replace"]
            .into_iter()
            .find(|r| stderr.contains(&format!("bald: {r}-link")))
            .unwrap_or_else(|| {
                assert!(stderr.contains("bald:  startup:"), "{stderr}");
                "full"
            });
        (fs::read(self.dir.join(name)).unwrap(), route)
    }

    fn provider(&self, name: &str, version: u8, value: u8, tls: usize) -> Provider {
        let mut src = format!(
            r#"
.text
.globl body
.type body,@function
body: mov ${version}, %eax; ret
.size body,.-body
.symver body,public@@V{version},remove
.globl only_{name}
.type only_{name},@function
only_{name}: mov ${value}, %eax; ret
.size only_{name},.-only_{name}
"#
        );
        if tls != 0 {
            src.push_str(&format!(
                r#"
.section .tdata,"awT",@progbits
.balign 8
.globl state
.type state,@tls_object
state: .long 11; .zero {tls}
.size state,.-state
"#
            ));
        }
        let object = self.assemble(name, &src);
        let script = format!("V{version} {{}};");
        fs::write(self.dir.join(format!("{name}.map")), &script).unwrap();
        let soname = format!("lib{name}.so");
        let (image, _) = self.link(
            &soname,
            &["-shared", "-soname", &soname, &format!("--version-script={name}.map"), &format!("{name}.o")],
        );
        let provider = Provider { object, script, soname, image };
        provider.validate().unwrap();
        provider
    }
}

#[derive(Clone)]
struct Provider {
    object: Vec<u8>,
    script: String,
    soname: String,
    image: Vec<u8>,
}

impl Provider {
    fn validate(&self) -> Result<Library<'_>, Error> {
        let request = ProviderRequest {
            soname: self.soname.as_bytes(),
            hashes: Both,
            version_script: Some(self.script.as_bytes()),
            version_symbols: true,
        };
        validate_library(&Options { reserved: true, ..Options::default() }, &[&self.object], &self.image, request)
            .map(|p| p.1)
    }
}

#[derive(Clone, Copy)]
struct Edit {
    bump: u8,
    indirect_public: bool,
    use_b: bool,
    reverse: bool,
    version: u8,
    tls: usize,
}

impl Edit {
    fn source(self) -> String {
        let which = if self.use_b { "only_b" } else { "only_a" };
        let indirect = if self.indirect_public { "public" } else { which };
        let load = if self.tls == 0 { "" } else { "mov state@GOTTPOFF(%rip),%rax\nadd %fs:(%rax),%ebx" };
        format!(
            r#"
.text
.globl _start
.type _start,@function
_start:
  call public@PLT
  mov %eax,%ebx
  call {which}@PLT
  add %eax,%ebx
  mov {indirect}@GOTPCREL(%rip),%rax
  call *%rax
  add %eax,%ebx
  add ${},%ebx
  {load}
  mov %ebx,%edi
  mov $60,%eax
  syscall
.size _start,.-_start
"#,
            self.bump
        )
    }

    fn result(self) -> i32 {
        let public = if self.reverse { 2 } else { self.version };
        let only = if self.use_b { 9 } else { 7 };
        let indirect = if self.indirect_public { public } else { only };
        i32::from(public + only + indirect + self.bump + if self.tls == 0 { 0 } else { 11 })
    }
}

struct Stage {
    edit: Edit,
    object: Vec<u8>,
    image: Vec<u8>,
    providers: [Provider; 2],
    now: bool,
    mode: Mode,
}

impl Stage {
    fn check(&self, image: &[u8]) -> Result<Coverage, Error> {
        let a = self.providers[0].validate()?;
        let b = self.providers[1].validate()?;
        let mut deps = [&a, &b].map(|library| Dependency { library, as_needed: false });
        if self.edit.reverse {
            deps.swap(0, 1)
        }
        let req = Request {
            libraries: &deps,
            interpreter: Some(LOADER.as_bytes()),
            search: Some(Search::Runpath(b"$ORIGIN")),
            hashes: Both,
            now: self.now,
            legacy_dtags: false,
        };
        let opts = Options { reserved: true, pie: Some(self.mode), ..Options::default() };
        let (coverage, _) = validate_client_with_layout(&[&self.object], image, req, &opts)?;
        Ok(coverage)
    }

    fn reject(&self, image: &[u8], reason: &str) {
        let result = self.check(image);
        assert!(
            matches!(&result,Err(Error::Contradiction(msg)) if msg.contains(reason)),
            "expected {reason:?}: {result:?}"
        );
    }
}

fn section(image: &[u8], name: &[u8]) -> std::ops::Range<usize> {
    let out = parse_pie(image).unwrap();
    let s = out.sections.iter().find(|s| s.name == name).unwrap();
    s.offset as usize..(s.offset + s.size) as usize
}

fn history(h: &Harness<'_>, now: bool) {
    let initial = Edit { bump: 0, indirect_public: true, use_b: false, reverse: false, version: 1, tls: 0 };
    let patch = Edit { bump: 1, ..initial };
    let pointer = Edit { indirect_public: false, ..patch };
    let import = Edit { use_b: true, ..pointer };
    let reverse = Edit { reverse: true, ..import };
    let version = Edit { version: 3, ..import };
    let tls = Edit { tls: 4, ..version };
    let grow = Edit { tls: 12, ..tls };
    let mut previous: Option<Stage> = None;
    let mut routes = Vec::new();
    for edit in [initial, patch, patch, pointer, import, reverse, import, version, tls, grow] {
        let providers = if let Some(old) = &previous {
            let mut providers = old.providers.clone();
            if old.edit.version != edit.version || old.edit.tls != edit.tls {
                providers[0] = h.provider("a", edit.version, 7, edit.tls);
            }
            providers
        } else {
            [h.provider("a", edit.version, 7, 0), h.provider("b", 2, 9, 0)]
        };
        let object = match &previous {
            Some(old) if old.edit.source() == edit.source() => old.object.clone(),
            _ => h.assemble("entry", &edit.source()),
        };
        let [a, b] = if edit.reverse { ["libb.so", "liba.so"] } else { ["liba.so", "libb.so"] };
        let (image, route) = h.link(
            "app",
            &[
                "-z",
                if now { "now" } else { "lazy" },
                "-pie",
                "-e",
                "_start",
                "--dynamic-linker",
                LOADER,
                "--enable-new-dtags",
                "-rpath",
                "$ORIGIN",
                "entry.o",
                "--no-as-needed",
                a,
                b,
            ],
        );
        routes.push(route);
        let stage = Stage { edit, object, image, providers, now, mode: Mode::Rela };
        let coverage = stage.check(&stage.image).unwrap_or_else(|e| panic!("{routes:?}: {e}"));
        let count = 3 + usize::from(edit.tls != 0);
        assert_eq!((coverage.fields, coverage.dynamic_fields), (count, count));
        // Independent smoke test with the real loader and the current DSOs.
        let result = Command::new(h.dir.join("app")).env_clear().status().unwrap();
        assert_eq!(result.code(), Some(edit.result()));
        let mut bad = stage.image.clone();
        let spare = section(&bad, b".got").end - 1;
        bad[spare] = 1;
        stage.reject(&bad, "spare");
        let mut bad = stage.image.clone();
        let spare = section(&bad, b".rela.dyn").end;
        bad[spare] = 1;
        stage.reject(&bad, "spare");
        if let Some(old) = &previous {
            if old.edit.bump != edit.bump {
                stage.reject(&old.image, "unrelocated byte");
            } else if old.edit.indirect_public != edit.indirect_public {
                let mut bad = stage.image.clone();
                let to = section(&bad, b".got").start;
                let from = section(&old.image, b".got").start;
                // Both imports now start at zero. The choice of symbol
                // lives in the GLOB_DAT relocation.
                assert_eq!(bad[to..to + 8], [0; 8]);
                assert_eq!(old.image[from..from + 8], [0; 8]);
                bad[to] = 1;
                stage.reject(&bad, "initial value");
                let mut stale = stage.image.clone();
                let to = section(&stale, b".rela.dyn").start + 12;
                let from = section(&old.image, b".rela.dyn").start + 12;
                assert_ne!(stale[to..to + 4], old.image[from..from + 4]);
                stale[to..to + 4].copy_from_slice(&old.image[from..from + 4]);
                stage.reject(&stale, "wrong PLT or GOT use");
            } else if old.edit.use_b != edit.use_b {
                stage.reject(&old.image, "import");
            } else if old.edit.reverse != edit.reverse {
                stage.reject(&old.image, "DT_NEEDED");
            } else if old.edit.version != edit.version {
                stage.reject(&old.image, "version");
                let mut bad = stage.providers[0].clone();
                let prev = &old.providers[0].image;
                let to = section(&bad.image, b".gnu.hash").end - 4;
                let from = section(prev, b".gnu.hash").end - 4;
                assert_ne!(bad.image[to..to + 4], prev[from..from + 4]);
                bad.image[to..to + 4].copy_from_slice(&prev[from..from + 4]);
                assert!(matches!(bad.validate(),Err(Error::Contradiction(s)) if s.contains("hash")));
            } else if old.edit.tls != edit.tls {
                let mut stale = stage.providers[0].clone();
                stale.image = old.providers[0].image.clone();
                assert!(matches!(stale.validate(), Err(Error::Contradiction(_))));
            }
        }
        previous = Some(stage);
    }
    assert_eq!(&routes[..3], &["full", "patch", "null"]);
    assert!(routes[3..].contains(&"full"));
    eprintln!("{} now={now}: {routes:?}", h.threads);
}

#[test]
fn check_every_dynamic_history_stage() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    for (threads, now) in [("--threads=1", false), ("--threads=4", true)] {
        let temp = tempfile::tempdir().unwrap();
        history(&Harness { linker: &linker, dir: temp.path(), threads }, now);
    }
}

// Four even pointers, one odd pointer and a GLOB_DAT import share the
// same output. Move one packed site without changing the table size.
fn pointer_history(h: &Harness<'_>, mode: Mode) {
    let a = h.provider("a", 1, 7, 0);
    let b = h.provider("b", 2, 9, 0);
    let mut previous: Option<Stage> = None;
    let mut routes = Vec::new();
    for (bump, moved) in [(0, false), (1, false), (1, false), (1, true), (1, false)] {
        let edit = Edit { bump, indirect_public: true, use_b: false, reverse: false, version: 1, tls: 0 };
        let pair = if moved { "0,_start+2" } else { "_start+2,0" };
        let site = if moved { 24 } else { 16 };
        let check = format!(
            r#"
  lea _start(%rip), %rax
  cmp %rax, table+41(%rip)
  jne .Lbad
  add $2,%rax
  cmp %rax, table+{site}(%rip)
  je .Lgood
.Lbad: mov $255,%edi
.Lgood:
.pushsection .data
.balign 8
table:
  .quad _start,_start+1,{pair},_start+4
  .byte 0
  .quad _start
.popsection
  mov $60,%eax"#
        );
        let object = h.assemble("entry", &edit.source().replace("mov $60,%eax", &check));
        let mut args = vec![
            "-pie",
            "-e",
            "_start",
            "--dynamic-linker",
            LOADER,
            "--enable-new-dtags",
            "-rpath",
            "$ORIGIN",
            "entry.o",
            "--no-as-needed",
            "liba.so",
            "libb.so",
        ];
        if mode == Mode::Relr {
            args.extend(["-z", "pack-relative-relocs"]);
        }
        let (image, route) = h.link("app", &args);
        routes.push(route);
        let stage = Stage { edit, object, image, providers: [a.clone(), b.clone()], now: false, mode };
        let coverage = stage.check(&stage.image).unwrap_or_else(|e| panic!("{routes:?}: {e}"));
        // 5 relative writes, 3 imports. 3 additional PC-relative fields.
        assert_eq!((coverage.fields, coverage.dynamic_fields), (11, 8));
        let result = Command::new(h.dir.join("app")).env_clear().status().unwrap();
        assert_eq!(result.code(), Some(edit.result()));
        let mut bad = stage.image.clone();
        let addend = section(&bad, b".rela.dyn").start + 16;
        bad[addend] ^= 1;
        stage.reject(&bad, "RELA site or addend");
        if mode == Mode::Relr {
            let table = section(&stage.image, b".relr.dyn");
            let mut bad = stage.image.clone();
            bad[table.end] = 1;
            stage.reject(&bad, "spare");
            if let Some(old) = &previous
                && old.object != stage.object
                && old.edit.bump == bump
            {
                let from = section(&old.image, b".relr.dyn");
                let mut bad = stage.image.clone();
                assert_ne!(bad[table.start + 8..table.end], old.image[from.start + 8..from.end]);
                bad[table.start + 8..table.end].copy_from_slice(&old.image[from.start + 8..from.end]);
                stage.reject(&bad, "unexpected RELR site");
            }
        }
        previous = Some(stage);
    }
    eprintln!("{} {mode:?}: {routes:?}", h.threads);
    assert_eq!(&routes[..3], &["full", "patch", "null"]);
}

#[test]
fn check_relative_and_imported_writes_in_one_history() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    for mode in [Mode::Rela, Mode::Relr] {
        let temp = tempfile::tempdir().unwrap();
        pointer_history(&Harness { linker: &linker, dir: temp.path(), threads: "--threads=4" }, mode);
    }
}

#[test]
fn retained_provider_before_first_import() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let h = Harness { linker: &linker, dir: dir.path(), threads: "--threads=1" };
    let a = h.provider("a", 1, 7, 0);
    let library = a.validate().unwrap();
    let object = h.assemble(
        "entry",
        r#"
.text
.globl _start
.type _start,@function
_start: mov $60,%eax; xor %edi,%edi; syscall
.size _start,.-_start
.data
.balign 8
.quad _start
.byte 0
.quad _start
"#,
    );
    let (image, _) = h.link(
        "app",
        &[
            "-pie",
            "-z",
            "pack-relative-relocs",
            "-e",
            "_start",
            "--dynamic-linker",
            LOADER,
            "--no-as-needed",
            "liba.so",
            "entry.o",
        ],
    );
    let deps = [Dependency { library: &library, as_needed: false }];
    let request = Request {
        libraries: &deps,
        interpreter: Some(LOADER.as_bytes()),
        search: None,
        hashes: Both,
        now: false,
        legacy_dtags: false,
    };
    let opts = Options { reserved: true, pie: Some(Mode::Relr), ..Options::default() };
    let validate = |image: &[u8]| {
        validate_client_with_layout(&[&object], image, request, &opts)
            .map(|(c, client)| (c.dynamic_fields, client.imports().len(), client.needed().to_vec()))
    };
    assert_eq!(validate(&image).unwrap(), (2, 0, vec![0]));
    let mut bad = image.clone();
    let start = section(&bad, b".dynstr").start;
    bad[start + 1] ^= 1;
    assert!(matches!(validate(&bad),Err(Error::Contradiction(s)) if s.contains("DT_NEEDED")));
    let addend = section(&image, b".rela.dyn").start + 16;
    let mut bad = image;
    bad[addend] ^= 1;
    assert!(matches!(validate(&bad),Err(Error::Contradiction(s)) if s.contains("RELA site")));
}

// Compare the active table and all pointer bytes relative to the input
// symbols. Removing the last packed write changes the fresh link's bases.
fn relative_table(image: &[u8], slots: &[usize]) -> (Vec<u64>, Vec<u8>, u64) {
    let elf = parse_pie(image).unwrap();
    let data = elf.sections.iter().find(|s| s.name == b".data").unwrap();
    let relr = elf.sections.iter().find(|s| s.name == b".relr.dyn").map_or(&[][..], |s| s.data);
    let words = relr
        .as_chunks::<8>()
        .0
        .iter()
        .map(|&word| {
            let w = u64::from_le_bytes(word);
            if w & 1 == 0 { w - data.addr } else { w }
        })
        .collect();
    let mut pointers = data.data.to_vec();
    for at in slots.iter().map(|i| i * 8).chain([529]) {
        let field = &mut pointers[at..at + 8];
        let value = u64::from_le_bytes(field[..].try_into().unwrap());
        field.copy_from_slice(&value.wrapping_sub(elf.entry).to_le_bytes());
    }
    let rela = &image[section(image, b".rela.dyn")];
    assert_eq!(u64::from_le_bytes(rela[..8].try_into().unwrap()), data.addr + 529);
    let addend = u64::from_le_bytes(rela[16..].try_into().unwrap()).wrapping_sub(elf.entry);
    (words, pointers, addend)
}

fn packed_object(h: &Harness<'_>, slots: &[usize], delta: u8) -> Vec<u8> {
    use std::fmt::Write as _;
    let mut source = String::from(
        r#"
.text
.globl _start
.type _start,@function
_start:
.cfi_startproc
  # Recover delta from the odd RELA pointer. Every nonzero packed
  # pointer must equal the runtime entry address plus delta and slot.
  lea table(%rip),%rax
  lea _start(%rip),%rdx
  mov %rdx,%rdi
  sub 529(%rax),%rdi
  add %rdi,%rdx
  xor %ecx,%ecx
1:
  mov (%rax,%rcx,8),%rsi
  test %rsi,%rsi
  jz 2f
  cmp %rdx,%rsi
  jne 3f
  add $16,%edi
2:
  inc %rdx
  inc %ecx
  cmp $65,%ecx
  jb 1b
  mov $60,%eax
  syscall
3:
  mov $255,%edi
  mov $60,%eax
  syscall
.cfi_endproc
.size _start,.-_start
.data
.balign 8
.globl table
table:
"#,
    );
    for &slot in slots {
        writeln!(source, ".org {}\n.quad _start+{}", slot * 8, usize::from(delta) + slot).unwrap();
    }
    writeln!(source, ".org 529\n.quad _start-{delta}\n.size table,.-table").unwrap();
    h.assemble("entry", &source)
}

// Extend the two-edit RELR proof through real re-placement. The odd
// pointer keeps RELA active even when the last packed site is removed.
#[test]
fn packed_edits_match_fresh_images() {
    use bald_validate::validate_client_history;
    use bald_validate_invocation::Driver;

    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let h = Harness { linker: &linker, dir: tmp.path(), threads: "--threads=1" };
    let a = h.provider("a", 1, 7, 0);
    let library = a.validate().unwrap();
    let deps = [Dependency { library: &library, as_needed: false }];
    let args = [
        "-pie",
        "-e",
        "_start",
        "--eh-frame-hdr",
        "--dynamic-linker",
        LOADER,
        "-z",
        "pack-relative-relocs",
        "--no-as-needed",
        "liba.so",
        "entry.o",
    ];
    let request = Request {
        libraries: &deps,
        interpreter: Some(LOADER.as_bytes()),
        search: None,
        hashes: Both,
        now: false,
        legacy_dtags: false,
    };
    let options = Options { driver: Some(Driver::Gnu), replaced: true, pie: Some(Mode::Relr), ..Options::default() };
    let mut prior = Vec::<(Vec<u8>, Vec<u8>)>::new();
    // Slots 63 and 64 straddle the first bitmap's upper boundary.
    const LAST: u64 = 1 << 63 | 1;
    let edits: &[(&[usize], u8, &[u64])] = &[
        (&[0, 1], 1, &[0, 3]),
        (&[0, 1], 2, &[0, 3]),
        (&[0, 1], 2, &[0, 3]),
        (&[0, 2], 2, &[0, 5]),
        (&[1, 2], 3, &[8, 3]),
        (&[0, 63], 4, &[0, LAST]),
        (&[0, 64], 5, &[0, 512]),
        (&[0, 63, 64], 6, &[0, LAST, 3]),
        (&[0], 7, &[0]),
        (&[], 8, &[]),
        (&[0, 2], 9, &[0, 5]),
        (&[0, 1], 1, &[0, 3]),
    ];
    for (step, &(slots, delta, expected_words)) in edits.iter().enumerate() {
        let object = if step == 2 { fs::read(h.dir.join("entry.o")).unwrap() } else { packed_object(&h, slots, delta) };
        let (image, route) = h.link("app", &args);
        let expected = match step {
            0 => "full",
            2 => "null",
            _ => "replace",
        };
        assert_eq!(route, expected, "step {step}");
        // Use the identical invocation and inputs in an empty directory.
        // The fresh linker has neither the previous output nor a cache.
        let empty = tempfile::tempdir().unwrap();
        fs::write(empty.path().join("liba.so"), &a.image).unwrap();
        fs::write(empty.path().join("entry.o"), &object).unwrap();
        let cold = Harness { dir: empty.path(), ..h };
        let (fresh, route) = cold.link("app", &args);
        assert_eq!(route, "full");
        let check = |bytes: &[u8]| {
            let earlier = prior.iter().map(|(img, obj)| (img.as_slice(), vec![obj.as_slice()]));
            validate_client_history(earlier, &[&object], bytes, request, &options).map(|(coverage, _)| coverage)
        };
        let current = check(&image).unwrap_or_else(|e| panic!("step {step}: {e}"));
        let (reference, _) = validate_client_with_layout(&[&object], &fresh, request, &options).unwrap();
        assert_eq!(current, reference);
        assert_eq!((current.frames, current.dynamic_fields), (1, slots.len() + 1));
        let table = relative_table(&image, slots);
        assert_eq!(table, relative_table(&fresh, slots), "step {step}");
        assert_eq!(table.0, expected_words);
        assert_eq!(table.2, u64::from(delta).wrapping_neg());

        for dir in [h.dir, cold.dir] {
            let result = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).status().unwrap();
            assert_eq!(result.code(), Some(i32::from(delta) + 16 * slots.len() as i32), "step {step}");
        }

        let reject = |bad: &[u8], reason: &str| {
            let error = check(bad).unwrap_err();
            assert!(matches!(&error, Error::Contradiction(msg) if msg.contains(reason)), "step {step}: {error}");
        };
        let packed = section(&image, b".relr.dyn");
        if step == 1 || step == 3 {
            let old = &prior.last().unwrap().0;
            let (at, reason) = if step == 1 {
                (section(&image, b".rela.dyn").start + 16, "unexpected RELA site")
            } else {
                (packed.start + 8, "unexpected RELR site")
            };
            let mut bad = image.clone();
            bad[at..at + 8].copy_from_slice(&old[at..at + 8]);
            reject(&bad, reason);
        }
        if step == 1 {
            let at = section(&image, b".data").start;
            let mut bad = image.clone();
            bad[at..at + 8].copy_from_slice(&prior[0].0[at..at + 8]);
            reject(&bad, "relocation type 1");
        }
        if step == 8 || step == 9 {
            // The same bytes only explain the same fixed slot. At zero
            // length the header must still denote a mapped, verified slot.
            let elf = parse_pie(&image).unwrap();
            let index = elf.segments.iter().position(|p| p.kind == 1 && p.offset == 0).unwrap();
            let load = &elf.segments[index];
            let at = elf.phoff as usize + index * 56;
            let mut bad = image.clone();
            if step == 8 {
                bad[at + 40..at + 48].copy_from_slice(&(load.memsz + 8).to_le_bytes());
                reject(&bad, "spare after .relr.dyn");
            } else {
                assert!(packed.is_empty());
                let end = (packed.start as u64).to_le_bytes();
                bad[at + 32..at + 40].copy_from_slice(&end);
                bad[at + 40..at + 48].copy_from_slice(&end);
                reject(&bad, "empty RELR table requires prior slot");
            }
        }
        if step == 9 {
            let alone = validate_client_with_layout(&[&object], &image, request, &options);
            assert!(matches!(alone, Err(Error::Contradiction(msg)) if msg.contains("requires prior slot")));
            let mut bad = image.clone();
            bad[packed.start..packed.start + 8].fill(0);
            reject(&bad, "unexplained retired RELR bytes");
        }
        if step == 8 {
            // The retained words must have a verified source.
            let alone = validate_client_with_layout(&[&object], &image, request, &options);
            assert!(matches!(alone, Err(Error::Contradiction(msg)) if msg.contains("spare after .relr.dyn")));
        }
        if (8..=10).contains(&step) {
            // Damage a retired word, then a byte beyond the high-water mark.
            for at in [packed.end, packed.start + 24] {
                let mut bad = image.clone();
                bad[at] ^= 1;
                reject(&bad, "unexplained retired RELR bytes");
            }
        }
        if step == 11 {
            // A fresh link may reset the slot to its original capacity and zero fill.
            assert_eq!(check(&fresh).unwrap(), reference);
            // A valid final image cannot excuse a corrupted ancestor.
            let (old, _) = &mut prior[8];
            old[packed.start + 8] ^= 1;
            let history = prior.iter().map(|(img, obj)| (img.as_slice(), vec![obj.as_slice()]));
            let error = validate_client_history(history, &[&object], &image, request, &options).err().unwrap();
            assert!(
                matches!(&error, Error::Contradiction(msg) if msg.contains("history stage 8") && msg.contains("retired RELR")),
                "{error}"
            );
        }
        prior.push((image, object));
    }
}
