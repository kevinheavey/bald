#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, Options, validate_client, validate_library, validate_library_with_binding};
use bald_validate_client::{Client, Dependency, Request, Search};
use bald_validate_dynsym::{Binding, HashStyle, Library};
use bald_validate_elf::{Elf, Section, parse_pie};
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

mod composition;

const INTERP: &str = "/lib64/ld-linux-x86-64.so.2";
const SEARCH: &str = "$ORIGIN/libs:/lib";

fn run(dir: &Path, cmd: &mut Command) {
    let output = cmd.current_dir(dir).output().unwrap();
    assert!(output.status.success(), "{cmd:?}: {output:?}");
}

fn assemble(dir: &Path, source: &str) -> Vec<u8> {
    let source = format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n");
    fs::write(dir.join("input.s"), source).unwrap();
    run(dir, Command::new("as").args(["--64", "-o", "input.o", "input.s"]));
    fs::read(dir.join("input.o")).unwrap()
}

fn linker() -> Command {
    let mut ld = if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut cmd = Command::new(fs::canonicalize(path).unwrap());
        // GNU and LLD differ on a weak import first seen in a skipped
        // provider. See scripts/probe-weak-version.py.
        cmd.arg0("ld.bfd").args(["--no-fork", "--threads=1", "--no-incremental"]);
        cmd
    } else {
        let mut cmd = Command::new("ld.bfd");
        cmd.args(["--no-dynamic-linker", "-z", "separate-code"]);
        cmd
    };
    ld.args(["--build-id=none", "--hash-style=both"]);
    ld
}

struct Provider {
    object: Vec<u8>,
    image: Vec<u8>,
    name: String,
    script: String,
}

impl Provider {
    fn build(dir: &Path, name: &str, version: u8) -> Self {
        let source = format!(
            r#"
            .globl body
            .type body,@function
            body: mov ${version}, %eax
            ret
            .size body,.-body
            .symver body,public@@V{version},remove
            .globl only_{name}
            .type only_{name},@function
            only_{name}: ret
            .size only_{name},.-only_{name}
            .data
            .balign 8
            .globl data_{name}
            .type data_{name},@object
            data_{name}: .quad 7
            .size data_{name},.-data_{name}
        "#
        );
        let object = assemble(dir, &source);
        let script = format!("V{version} {{}};");
        let name = format!("lib{name}.so");
        fs::write(dir.join("script"), &script).unwrap();
        run(dir, linker().args(["-shared", "-soname", &name, "--version-script=script", "-o", &name, "input.o"]));
        Self { object, image: fs::read(dir.join(&name)).unwrap(), name, script }
    }

    fn validate(&self) -> Library<'_> {
        let request = bald_validate_dynsym::Request {
            soname: self.name.as_bytes(),
            hashes: HashStyle::Both,
            version_script: Some(self.script.as_bytes()),
            version_symbols: true,
        };
        let (report, library) = validate_library(&Options::default(), &[&self.object], &self.image, request).unwrap();
        assert_eq!((report.sections, report.fields), (2, 0));
        library
    }
}

fn section<'a>(image: &Elf<'a>, name: &[u8]) -> Section<'a> {
    *image.sections.iter().find(|s| s.name == name).unwrap()
}

fn request<'a>(libraries: &'a [Dependency<'a>]) -> Request<'a> {
    Request {
        libraries,
        now: false,
        legacy_dtags: false,
        interpreter: Some(INTERP.as_bytes()),
        search: Some(Search::Runpath(SEARCH.as_bytes())),
        hashes: HashStyle::Both,
    }
}

fn build(dir: &Path, calls: &str, req: Request<'_>) -> (Vec<u8>, Vec<u8>) {
    let source = format!(".globl _start\n.text\n_start: {calls}\nret\n");
    let input = assemble(dir, &source);
    (input, link_input(dir, req))
}

fn link_input(dir: &Path, req: Request<'_>) -> Vec<u8> {
    link_as(dir, req, "-pie")
}

fn link_as(dir: &Path, req: Request<'_>, mode: &str) -> Vec<u8> {
    link_with(dir, req, mode, linker())
}

fn link_with(dir: &Path, req: Request<'_>, mode: &str, mut ld: Command) -> Vec<u8> {
    ld.args(["-z", if req.now { "now" } else { "lazy" }]);
    ld.args([mode, "-e", "_start", "-o", "app", "input.o"]);
    if req.interpreter.is_some() {
        ld.args(["--dynamic-linker", INTERP]);
    }
    if let Some(search) = req.search {
        let (option, path) = match search {
            Search::Runpath(path) => ("--enable-new-dtags", path),
            Search::Rpath(path) => ("--disable-new-dtags", path),
        };
        ld.args([option, "-rpath", std::str::from_utf8(path).unwrap()]);
    }
    for d in req.libraries {
        ld.arg(if d.as_needed { "--as-needed" } else { "--no-as-needed" });
        ld.arg(std::str::from_utf8(d.library.soname()).unwrap());
    }
    run(dir, &mut ld);
    fs::read(dir.join("app")).unwrap()
}

fn validate<'a>(input: &[u8], output: &'a [u8], req: Request<'_>) -> Result<Client<'a>, Error> {
    let (report, client) = validate_client(&[input], output, req, false)?;
    assert_eq!(report.sections, 1);
    assert!(report.fields >= client.imports().len());
    assert_eq!(report.dynamic_fields, client.dynamic_fields());
    Ok(client)
}

#[test]
fn versioned_personality_pointer_needs_no_plt_or_got_slot() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let provider = Provider::build(dir, "a", 1);
    let library = provider.validate();
    let deps = [Dependency { library: &library, as_needed: true }];
    let req = request(&deps);
    let input = assemble(
        dir,
        r#"
        .globl _start
        .text
        _start: ret
        .section .data.rel.local.DW.ref.public,"aw",@progbits
        .p2align 3
        .weak DW.ref.public
        .hidden DW.ref.public
        .type DW.ref.public,@object
        DW.ref.public: .quad public
        .size DW.ref.public,8
    "#,
    );
    let output = link_input(dir, req);
    let (report, client) = validate_client(&[&input], &output, req, false).unwrap();
    assert_eq!((report.fields, report.dynamic_fields), (1, 1));
    let [import] = client.imports() else { panic!("expected one import") };
    assert_eq!((import.version, import.plt, import.got), (Some(b"V1".as_slice()), None, None));
    let image = parse_pie(&output).unwrap();
    let rela = section(&image, b".rela.dyn");
    assert_eq!(rela.size, 24);
    for offset in [0, 8, 12, 16] {
        let mut bad = output.clone();
        bad[rela.offset as usize + offset] ^= 1;
        let err = validate_client(&[&input], &bad, req, false).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong imported pointer relocation")), "{err}");
    }
}

#[test]
fn first_provider_supplies_the_default_version_in_either_order() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let b = Provider::build(dir, "b", 2);
    let a = a.validate();
    let b = b.validate();
    let a = Dependency { library: &a, as_needed: true };
    let b = Dependency { library: &b, as_needed: true };
    for libraries in [[a, b], [b, a]] {
        let req = request(&libraries);
        let (input, output) = build(dir, "call public@PLT; call only_a@PLT; call only_b@PLT; call public@PLT", req);
        let client = validate(&input, &output, req).unwrap();
        assert_eq!(client.needed(), [0, 1]);
        assert_eq!(client.imports().len(), 3);
        let public = client.imports().iter().find(|i| i.name == b"public").unwrap();
        let provider = libraries[0].library.lookup(b"public", None).unwrap();
        assert_eq!(public.version, provider.version);
        assert_eq!(public.definition, Some((0, provider.row)));
        let reversed = [libraries[1], libraries[0]];
        let error = validate(&input, &output, request(&reversed)).unwrap_err();
        assert!(matches!(error, Error::Contradiction(msg) if msg.contains("DT_NEEDED")));
    }
}

#[test]
fn weak_use_does_not_retain_a_provider() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let b = Provider::build(dir, "b", 2);
    let a = a.validate();
    let b = b.validate();
    let deps = [Dependency { library: &a, as_needed: true }, Dependency { library: &b, as_needed: true }];
    for calls in [".weak absent; call absent@PLT; call only_b@PLT", ".weak public; call public@PLT; call only_b@PLT"] {
        let req = request(&deps);
        let (input, output) = build(dir, calls, req);
        let result = validate(&input, &output, req).unwrap();
        assert_eq!(result.needed(), [1]);
        let weak = result.imports().iter().find(|i| i.weak).unwrap();
        assert_eq!(weak.definition.map(|d| d.0), if weak.name == b"public" { Some(1) } else { None });
        let forced = [Dependency { library: &a, as_needed: false }, deps[1]];
        let err = validate(&input, &output, request(&forced)).unwrap_err();
        assert!(matches!(err, Error::Contradiction(msg) if msg.contains("DT_NEEDED")));
    }
}

#[test]
fn no_as_needed_preserves_unused_providers_and_search_metadata() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let b = Provider::build(dir, "b", 2);
    let a = a.validate();
    let b = b.validate();
    let deps = [Dependency { library: &a, as_needed: false }, Dependency { library: &b, as_needed: false }];
    for search in [None, Some(Search::Rpath(SEARCH.as_bytes())), Some(Search::Runpath(SEARCH.as_bytes()))] {
        let req = Request { search, ..request(&deps) };
        let (input, output) = build(dir, "call public@PLT", req);
        let result = validate(&input, &output, req).unwrap();
        assert_eq!(result.needed(), [0, 1]);
        let bad = Request { search: Some(Search::Runpath(b"/other")), ..req };
        assert!(validate(&input, &output, bad).is_err());
        let bad = Request { interpreter: Some(b"/other"), ..req };
        assert!(validate(&input, &output, bad).is_err());
    }
}

#[test]
fn dropped_dependencies_wrong_versions_and_corrupt_dispatch_are_independent() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let b = Provider::build(dir, "b", 2);
    let a = a.validate();
    let b = b.validate();
    let deps = [Dependency { library: &a, as_needed: true }, Dependency { library: &b, as_needed: true }];
    let req = request(&deps);
    let (input, output) = build(dir, "call public@PLT; call only_b@PLT", req);
    let client = validate(&input, &output, req).unwrap();
    let public = client.imports().iter().find(|i| i.name == b"public").unwrap();
    assert_eq!(public.version, Some(b"V1".as_slice()));
    let image = parse_pie(&output).unwrap();
    let offset = |name| section(&image, name).offset as usize;
    let dynamic = section(&image, b".dynamic");
    let needed = dynamic.data.as_chunks::<16>().0.iter().position(|row| row[0] == 1).unwrap();
    let mut bad = output.clone();
    bad[dynamic.offset as usize + 16 * needed] = 14; // DT_SONAME in place of DT_NEEDED
    let err = validate(&input, &bad, req).unwrap_err();
    assert!(matches!(err, Error::Contradiction(msg) if msg.contains("DT_NEEDED")));

    let mut bad = output.clone();
    let index = offset(b".gnu.version") + 2 * public.row;
    bad[index..index + 2].copy_from_slice(&1u16.to_le_bytes());
    let err = validate(&input, &bad, req).unwrap_err();
    assert!(matches!(err, Error::Contradiction(msg) if msg.contains("version")));

    for (name, pos) in [
        (b".interp".as_slice(), 1),
        (b".gnu.version_r", 4),
        (b".gnu.version_r", 16),
        (b".gnu.version_r", 24),
        (b".dynsym", public.row * 24 + 4),
        (b".hash", 4),
        (b".gnu.hash", 16),
        (b".got.plt", 0),
        (b".got.plt", 24),
        (b".plt", 2),
        (b".plt", 16 + 2),
        (b".plt", 16 + 7),
        (b".plt", 16 + 12),
        (b".rela.plt", 0),
        (b".rela.plt", 8),
        (b".rela.plt", 16),
    ] {
        let mut bad = output.clone();
        bad[offset(name) + pos] ^= 1;
        assert!(validate(&input, &bad, req).is_err(), "accepted {name:?}+{pos}");
    }

    // Both JUMP_SLOT rows and both stubs remain well formed, but they now
    // connect the opposite imports to the original callers.
    let mut bad = output.clone();
    let symbols = offset(b".rela.plt") + 12;
    for i in 0..4 {
        bad.swap(symbols + i, symbols + 24 + i);
    }
    assert!(matches!(validate(&input, &bad, req), Err(Error::Contradiction(msg)) if msg.contains("expected target")));
}

#[test]
fn direct_and_imported_calls_share_an_image_but_have_distinct_targets() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let a = a.validate();
    let deps = [Dependency { library: &a, as_needed: true }];
    let req = Request { interpreter: None, search: None, ..request(&deps) };
    let entry = assemble(dir, ".globl _start\n_start: call helper; call public@PLT; ret");
    fs::rename(dir.join("input.o"), dir.join("entry.o")).unwrap();
    let other =
        assemble(dir, ".globl helper\nhelper: mov state(%rip),%eax; call public@PLT; ret\n.data\nstate: .long 7");
    let inputs = [entry.as_slice(), other.as_slice()];
    for stripped in [false, true] {
        let mut ld = linker();
        if stripped {
            ld.arg("-s");
        }
        run(
            dir,
            ld.args([
                "--no-dynamic-linker",
                "-pie",
                "-e",
                "_start",
                "-o",
                "app",
                "entry.o",
                "input.o",
                "--as-needed",
                "liba.so",
            ]),
        );
        let output = fs::read(dir.join("app")).unwrap();
        let (report, client) = validate_client(&inputs, &output, req, stripped).unwrap();
        assert_eq!((report.sections, report.fields, client.imports().len()), (3, 4, 1));
        let image = parse_pie(&output).unwrap();
        let text = section(&image, b".text");
        let data = section(&image, b".data");
        for offset in [text.offset + 1, text.offset + 6, data.offset] {
            let mut bad = output.clone();
            bad[offset as usize] ^= 1;
            assert!(matches!(validate_client(&inputs, &bad, req, stripped), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn eager_and_lazy_got_addresses_and_dispatch() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let a = a.validate();
    let deps = [Dependency { library: &a, as_needed: true }];
    for now in [true, false] {
        for calls in [
            "call public@PLT; call only_a@PLT",
            "mov public@GOTPCREL(%rip),%rax; call *only_a@GOTPCREL(%rip)",
            "mov public@GOTPCREL(%rip),%rax; call only_a@PLT",
            "mov data_a@GOTPCREL(%rip),%rax; call public@PLT",
            "mov public@GOTPCREL(%rip),%rax; call public@PLT; call only_a@PLT",
            "mov public@GOTPCREL(%rip),%rax; call public@PLT",
        ] {
            let req = Request { now, ..request(&deps) };
            let (input, output) = build(dir, calls, req);
            let client = validate(&input, &output, req).unwrap_or_else(|e| panic!("{calls}, now={now}: {e}"));
            let public = client.imports().iter().find(|i| i.name == b"public").unwrap();
            assert_eq!(public.got.is_some(), calls.contains("public@GOTPCREL"));
            assert_eq!(public.plt.is_some(), calls.contains("public@PLT"));
            assert!(validate(&input, &output, Request { now: !now, ..req }).is_err());
        }
    }
}

#[test]
fn plausible_global_slots_cannot_be_exchanged_or_duplicated() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let a = a.validate();
    let deps = [Dependency { library: &a, as_needed: true }];
    for now in [true, false] {
        let req = Request { now, ..request(&deps) };
        let (input, output) = build(dir, "mov public@GOTPCREL(%rip),%rax; call *only_a@GOTPCREL(%rip)", req);
        let client = validate(&input, &output, req).unwrap();
        assert_eq!(client.dynamic_fields(), 2);
        let image = parse_pie(&output).unwrap();
        let table = section(&image, b".rela.dyn");
        let at = table.offset as usize;
        assert_eq!(table.size, 48);
        let mut bad = output.clone();
        for i in 12..16 {
            bad.swap(at + i, at + i + 24);
        }
        let err = validate(&input, &bad, req).unwrap_err();
        assert!(matches!(err, Error::Contradiction(msg) if msg.contains("expected target")));
        let mut bad = output.clone();
        bad.copy_within(at..at + 8, at + 24);
        let err = validate(&input, &bad, req).unwrap_err();
        assert!(matches!(err, Error::Contradiction(msg) if msg.contains("GLOB_DAT")));
        for offset in [at + 8, at + 16, section(&image, b".got").offset as usize] {
            let mut bad = output.clone();
            bad[offset] ^= 1;
            assert!(validate(&input, &bad, req).is_err());
        }
    }
}

fn provider_call<'a>(object: &[u8], image: &'a [u8], name: &str, binding: Binding) -> Result<Library<'a>, Error> {
    let contract = bald_validate_dynsym::Request {
        soname: name.as_bytes(),
        hashes: HashStyle::Both,
        version_script: None,
        version_symbols: true,
    };
    let (report, library) = validate_library_with_binding(&Options::default(), &[object], image, contract, binding)?;
    assert_eq!(report.dynamic_fields, library.preemptible().len() + library.tls().writes());
    Ok(library)
}

#[test]
fn shared_self_call_respects_interposition_symbolic_binding_and_protection() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let override_obj = assemble(dir, ".globl target\n.type target,@function\ntarget: mov $9,%eax; ret");
    run(dir, linker().args(["-shared", "-soname", "libfirst.so", "-o", "libfirst.so", "input.o"]));
    let bytes = fs::read(dir.join("libfirst.so")).unwrap();
    let first = provider_call(&override_obj, &bytes, "libfirst.so", Binding::Preemptible).unwrap();
    let first = Dependency { library: &first, as_needed: false };
    for (binding, visibility, indirect) in [
        (Binding::Preemptible, "", true),
        (Binding::Symbolic, "", false),
        (Binding::SymbolicFunctions, "", false),
        (Binding::Preemptible, ".protected target", false),
        (Binding::Preemptible, ".hidden target", false),
    ] {
        let object = assemble(
            dir,
            &format!(
                r#"
            .globl caller, target
            .type caller,@function
            .type target,@function
            {visibility}
            caller: call target@PLT
            ret
            target: mov $7,%eax
            ret
        "#
            ),
        );
        let mut ld = linker();
        match binding {
            Binding::Preemptible => {}
            Binding::Symbolic => {
                ld.arg("-Bsymbolic");
            }
            Binding::SymbolicFunctions => {
                ld.arg("-Bsymbolic-functions");
            }
        }
        run(dir, ld.args(["-shared", "-soname", "libself.so", "-o", "libself.so", "input.o"]));
        let output = fs::read(dir.join("libself.so")).unwrap();
        let library = provider_call(&object, &output, "libself.so", binding).unwrap();
        assert_eq!(library.preemptible().len(), usize::from(indirect));
        let this = Dependency { library: &library, as_needed: false };
        for libraries in [[first, this], [this, first]] {
            let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&libraries) };
            let (input, app) = build(dir, "call caller@PLT; mov %eax,%edi; mov $60,%eax; syscall", req);
            let client = validate(&input, &app, req).unwrap();
            let source = client.imports()[0].definition.unwrap().0;
            assert_eq!(client.provider_calls().len(), usize::from(indirect));
            if indirect {
                let call = client.provider_calls()[0];
                assert_eq!(call.reference, (source, library.lookup(b"target", None).unwrap().row));
                assert_eq!(call.definition, (0, libraries[0].library.lookup(b"target", None).unwrap().row));
            }
            // Independent execution of this known assembly fixture only.
            // Neither library nor client validation depends on a loader.
            if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                let result = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                assert_eq!(result.code(), Some(if indirect && source == 1 { 9 } else { 7 }));
            }
        }
        if visibility.is_empty() {
            let deps = [this];
            let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
            let (input, app) = build(
                dir,
                "call caller@PLT; mov %eax,%edi; mov $60,%eax; syscall\n.globl target\n.type target,@function\ntarget: mov $19,%eax; ret\n.size target,.-target",
                req,
            );
            let options = Options { driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
            let (_, client) = bald_validate::validate_client_with_layout(&[&input], &app, req, &options).unwrap();
            assert!(client.provider_calls().is_empty());
            assert_eq!(client.provider_overrides().len(), usize::from(indirect));
            if indirect {
                let over = client.provider_overrides()[0];
                assert_eq!(over.reference, (0, library.lookup(b"target", None).unwrap().row));
                assert_eq!(over.executable_row, 2);
            }
            if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                assert_eq!(status.code(), Some(if indirect { 19 } else { 7 }));
            }
        }
        if indirect {
            // Bypass the correct PLT slot and jump straight to the matching
            // in-library definition. That changes behavior with libfirst first.
            let image = parse_pie(&output).unwrap();
            let text = section(&image, b".text");
            let target = library.lookup(b"target", None).unwrap().symbol.value;
            let mut bad = output.clone();
            let field = text.offset as usize + 1;
            bad[field..field + 4].copy_from_slice(&((target - (text.addr + 5)) as i32).to_le_bytes());
            let err = provider_call(&object, &bad, "libself.so", binding).unwrap_err();
            assert!(matches!(err, Error::Contradiction(msg) if msg.contains("expected target")));
            assert!(provider_call(&object, &output, "libself.so", Binding::SymbolicFunctions).is_err());
        } else if visibility.is_empty() {
            assert!(provider_call(&object, &output, "libself.so", Binding::Preemptible).is_err());
        }
    }
}

fn tls_provider(dir: &Path, id: &str, value: u8) -> (Vec<u8>, Vec<u8>) {
    let source = format!(
        r#"
        .text
        nop
        .section .tdata,"awT",@progbits
        .balign 16
        .globl tls_{id}
        .type tls_{id},@tls_object
        tls_{id}: .long {value}
        .size tls_{id},4
        .section .tbss,"awT",@nobits
        .balign 32
        .globl zero_{id}
        .type zero_{id},@tls_object
        zero_{id}: .zero 4
        .size zero_{id},4
    "#
    );
    let object = assemble(dir, &source);
    let name = format!("lib{id}.so");
    run(dir, linker().args(["-shared", "-soname", &name, "-o", &name, "input.o"]));
    (object, fs::read(dir.join(&name)).unwrap())
}

#[test]
fn initial_exec_checks_the_module_even_when_both_offsets_are_zero() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (a, first) = tls_provider(dir, "a", 9);
    let (b, second) = tls_provider(dir, "b", 32);
    let left = provider_call(&a, &first, "liba.so", Binding::Preemptible).unwrap();
    let right = provider_call(&b, &second, "libb.so", Binding::Preemptible).unwrap();
    let elf = parse_pie(&second).unwrap();
    let tls = elf.segments.iter().position(|p| p.kind == 7).unwrap();
    let row = right.lookup(b"zero_b", None).unwrap().row;
    let offset = section(&elf, b".dynsym").offset as usize + 24 * row;
    // Both halves of the module and the two distinct interpretations
    // of symbol values (address versus template offset).
    for at in [elf.phoff as usize + 56 * tls + 40, section(&elf, b".tdata").offset as usize, offset + 4, offset + 8] {
        let mut bad = second.clone();
        bad[at] ^= 1;
        assert!(matches!(provider_call(&b, &bad, "libb.so", Binding::Preemptible), Err(Error::Contradiction(_))));
    }
    let a = Dependency { library: &left, as_needed: true };
    let b = Dependency { library: &right, as_needed: true };
    let source = r#"
        mov tls_b@GOTTPOFF(%rip),%rax
        mov %fs:(%rax),%edi
        mov tls_a@GOTTPOFF(%rip),%rcx
        sub %fs:(%rcx),%edi
        mov zero_b@GOTTPOFF(%rip),%r13
        or %fs:(%r13),%edi
        mov $60,%eax
        syscall
    "#;
    for (libraries, x, y) in [([a, b], 0, 1), ([b, a], 1, 0)] {
        for now in [false, true] {
            let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), now, ..request(&libraries) };
            let (input, app) = build(dir, source, req);
            let client = validate(&input, &app, req).unwrap();
            assert_eq!(client.needed(), [0, 1]);
            assert_eq!(client.dynamic_fields(), 3);
            let elf = parse_pie(&app).unwrap();
            let relas = section(&elf, b".rela.dyn");
            let site = |name: &[u8], provider, offset| {
                let import = client.imports().iter().find(|i| i.name == name).unwrap();
                assert_eq!(import.tls_offset, Some(offset));
                assert_eq!(import.definition.unwrap().0, provider);
                let slot = import.got.unwrap();
                let index = relas.data.as_chunks::<24>().0.iter().position(|r| r[..8] == slot.to_le_bytes()).unwrap();
                relas.offset as usize + index * 24
            };
            let left = site(b"tls_a", x, 0);
            let right = site(b"tls_b", y, 0);
            site(b"zero_b", y, 32);
            // Exchange only the relocation symbol indices. Both slots
            // still denote live TLS offsets with the right numeric value.
            let mut bad = app.clone();
            for byte in 12..16 {
                bad.swap(left + byte, right + byte);
            }
            let err = validate(&input, &bad, req).unwrap_err();
            assert!(matches!(err, Error::Contradiction(msg) if msg.contains("expected target")));
            for (at, value) in [(left + 8, 6), (left + 16, 1)] {
                let mut bad = app.clone();
                bad[at] = value;
                let err = validate(&input, &bad, req).unwrap_err();
                assert!(matches!(err, Error::Contradiction(msg) if msg.contains("TPOFF64")));
            }
            if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                assert_eq!(status.code(), Some(23));
            }
        }
    }
}

// These TLS fixtures exercise the classic helper PLT. Some GCC builds
// default to IBT and induce a split PLT, tested separately below.
fn gcc_tls(dir: &Path, mode: &str) -> Vec<u8> {
    let source = r#"
        extern __thread int tls_a, tls_b, zero_b;
        int get_pair(void) { return tls_b - tls_a + zero_b; }
        __asm__(".text\n.globl _start\n_start: call get_pair; mov %eax,%edi; mov $60,%eax; syscall");
    "#;
    fs::write(dir.join("input.c"), source).unwrap();
    run(
        dir,
        Command::new("gcc").args([
            "-O2",
            "-fPIC",
            "-fno-asynchronous-unwind-tables",
            "-fno-stack-protector",
            "-fcf-protection=none",
            mode,
            "-c",
            "input.c",
        ]),
    );
    fs::read(dir.join("input.o")).unwrap()
}

fn corruptions(input: &[u8], image: &[u8], reject: impl Fn(&[u8], &[u8]) -> bool) {
    let object = bald_validate_elf::parse(input).unwrap();
    let first = object.relas.iter().find(|r| matches!(r.kind, 19 | 34)).unwrap();
    let gd = first.kind == 19;
    let pair = section(&object, b".rela.text");
    let row = pair.data.as_chunks::<24>().0.iter().position(|r| r[..8] == first.offset.to_le_bytes()).unwrap();
    let call = pair.offset as usize + 24 * (row + 1);
    // Wrong call site, second symbol, or second addend.
    for at in [call, call + 12, call + 16] {
        let mut bad = input.to_vec();
        bad[at] ^= 1;
        assert!(reject(&bad, image), "call field at {at:#x}");
    }
    let output = bald_validate_elf::parse_pie(image).or_else(|_| bald_validate_elf::parse(image)).unwrap();
    let start = section(&output, b".text").offset as usize + first.offset as usize - if gd { 4 } else { 3 };
    for at in start..start + if gd { 16 } else { 9 } {
        let mut bad = image.to_vec();
        bad[at] ^= 1;
        assert!(reject(input, &bad), "rewrite byte at {at:#x}");
    }
}

#[test]
fn gcc_tls_pairs_relax_to_initial_exec_for_checked_providers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (a, first) = tls_provider(dir, "a", 9);
    let (b, second) = tls_provider(dir, "b", 32);
    let left = provider_call(&a, &first, "liba.so", Binding::Preemptible).unwrap();
    let right = provider_call(&b, &second, "libb.so", Binding::Preemptible).unwrap();
    let libraries = [Dependency { library: &left, as_needed: true }, Dependency { library: &right, as_needed: true }];
    for mode in ["-mtls-dialect=gnu", "-fno-plt", "-mtls-dialect=gnu2"] {
        let input = gcc_tls(dir, mode);
        for now in [true, false] {
            let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), now, ..request(&libraries) };
            let app = link_input(dir, req);
            let image = parse_pie(&app).unwrap();
            let result = validate(&input, &app, req);
            if !now && image.sections.iter().any(|s| s.name == b".rela.plt" && s.data == [0; 24]) {
                // Some GNU ld versions leave a zero relocation in the
                // lazy table. glibc fails before reaching _start.
                assert!(matches!(result, Err(Error::Contradiction(msg)) if msg.contains("lazy empty TLS")));
                continue;
            }
            let client = result.unwrap();
            assert_eq!(client.dynamic_fields(), 3);
            assert_eq!(client.imports().len(), 3);
            // Any spare word for the eliminated helper must be entirely
            // zero. The first three .got.plt words are checked separately.
            if let Some(reserved) = image
                .sections
                .iter()
                .find(|s| matches!(s.name, b".rela.dyn" | b".rela.plt") && s.data.starts_with(&[0; 24]))
            {
                let got = section(&image, b".got");
                let start = if image.sections.iter().any(|s| s.name == b".got.plt") { 0 } else { 24 };
                let spare = (start..got.data.len())
                    .step_by(8)
                    .find(|&at| client.imports().iter().all(|i| i.got != Some(got.addr + at as u64)))
                    .unwrap();
                for at in [got.offset as usize + spare, reserved.offset as usize + 8] {
                    let mut bad = app.clone();
                    bad[at] ^= 1;
                    assert!(validate(&input, &bad, req).is_err());
                }
            }
            corruptions(&input, &app, |src, out| validate(src, out, req).is_err());
            if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                assert_eq!(status.code(), Some(23));
            }
        }
    }
}

#[test]
fn gcc_tls_pairs_relax_to_local_exec_with_both_records_accounted_for() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (a, _) = tls_provider(dir, "a", 9);
    let (b, _) = tls_provider(dir, "b", 32);
    fs::write(dir.join("a.o"), &a).unwrap();
    fs::write(dir.join("b.o"), &b).unwrap();
    for mode in ["-mtls-dialect=gnu", "-fno-plt", "-mtls-dialect=gnu2"] {
        let input = gcc_tls(dir, mode);
        for gc in [false, true] {
            let options =
                Options { gc_sections: gc, driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
            let mut ld = linker();
            ld.args(["-static", if gc { "--gc-sections" } else { "--no-gc-sections" }]);
            run(dir, ld.args(["-e", "_start", "-o", "app", "input.o", "a.o", "b.o"]));
            let app = fs::read(dir.join("app")).unwrap();
            let report = bald_validate::validate(&options, &[&input, &a, &b], &app).unwrap();
            assert_eq!(report.fields, 7);
            if let Some(got) = bald_validate_elf::parse(&app).unwrap().sections.iter().find(|s| s.name == b".got") {
                let mut bad = app.clone();
                bad[got.offset as usize] ^= 1;
                assert!(bald_validate::validate(&options, &[&input, &a, &b], &bad).is_err());
            }
            corruptions(&input, &app, |src, out| bald_validate::validate(&options, &[src, &a, &b], out).is_err());
        }
    }
}

fn gcc_provider(dir: &Path, visibility: &str, mode: &str) -> (Vec<u8>, Vec<u8>) {
    let source = format!(
        r#"
        {visibility} __thread volatile int tls = 17;
        {visibility} __thread volatile int empty;
        int read_pair(void) {{ return tls + empty; }}
    "#
    );
    fs::write(dir.join("input.c"), source).unwrap();
    run(
        dir,
        Command::new("gcc").args([
            "-O2",
            "-fPIC",
            "-fno-asynchronous-unwind-tables",
            "-fno-stack-protector",
            "-fcf-protection=none",
            mode,
            "-c",
            "input.c",
        ]),
    );
    run(dir, linker().args(["-shared", "-soname", "libtls.so", "-o", "libtls.so", "input.o"]));
    (fs::read(dir.join("input.o")).unwrap(), fs::read(dir.join("libtls.so")).unwrap())
}

#[test]
fn shared_tls_access_obeys_the_client_scope() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // An override at a different offset, making module selection observable.
    let first = assemble(
        dir,
        r#"
        .text
        nop
        .section .tdata,"awT",@progbits
        .quad 0
        .globl tls
        .type tls,@tls_object
        tls: .long 91
        .size tls,4
    "#,
    );
    run(dir, linker().args(["-shared", "-soname", "libfirst.so", "-o", "libfirst.so", "input.o"]));
    let bytes = fs::read(dir.join("libfirst.so")).unwrap();
    let first = provider_call(&first, &bytes, "libfirst.so", Binding::Preemptible).unwrap();
    let first = Dependency { library: &first, as_needed: false };
    for mode in ["-ftls-model=initial-exec", "-mtls-dialect=gnu2"] {
        for visibility in ["", "static", "__attribute__((visibility(\"hidden\")))"] {
            let (obj, output) = gcc_provider(dir, visibility, mode);
            let library = provider_call(&obj, &output, "libtls.so", Binding::Preemptible)
                .unwrap_or_else(|e| panic!("{mode} {visibility}: {e}"));
            let second = Dependency { library: &library, as_needed: false };
            for libraries in [[first, second], [second, first]] {
                let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&libraries) };
                let (input, app) = build(dir, "call read_pair@PLT; mov %eax,%edi; mov $60,%eax; syscall", req);
                let client = validate(&input, &app, req).unwrap();
                let source = client.imports()[0].definition.unwrap().0;
                let overridden = visibility.is_empty() && source == 1;
                if visibility.is_empty() {
                    let row = library.lookup(b"tls", None).unwrap().row;
                    assert_eq!(client.provider_tls().len(), 2);
                    let binding = client.provider_tls().iter().find(|x| x.reference == (source, row)).unwrap();
                    assert_eq!(binding.definition, (0, libraries[0].library.lookup(b"tls", None).unwrap().row));
                    assert_eq!(binding.offset, if overridden { 8 } else { 0 });
                } else {
                    assert!(client.provider_tls().is_empty());
                }
                if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                    let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                    assert_eq!(status.code(), Some(if overridden { 91 } else { 17 }));
                }
            }
        }
    }
}

#[test]
fn shared_tls_rejects_retargeted_slots_and_bad_resolver_bytes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for mode in ["-ftls-model=initial-exec", "-mtls-dialect=gnu2"] {
        let (obj, output) = gcc_provider(dir, "", mode);
        let elf = parse_pie(&output).unwrap();
        let verify = |image: &[u8]| provider_call(&obj, image, "libtls.so", Binding::Preemptible).map(|_| ());
        verify(&output).unwrap();
        let desc = mode == "-mtls-dialect=gnu2";
        let rela = section(&elf, if desc { b".rela.plt" } else { b".rela.dyn" });
        let at = rela.offset as usize;
        assert_eq!(rela.size, 48);
        let mut bad = output.clone();
        for byte in 12..16 {
            bad.swap(at + byte, at + 24 + byte);
        }
        assert!(matches!(verify(&bad), Err(Error::Contradiction(msg)) if msg.contains("expected target")));
        // The resolver and all descriptor words are part of the proof.
        for table in elf.sections.iter().filter(|s| matches!(s.name, b".plt" | b".got" | b".got.plt" | b".text")) {
            for i in 0..table.data.len() {
                let mut bad = output.clone();
                bad[table.offset as usize + i] ^= 1;
                assert!(matches!(verify(&bad), Err(Error::Contradiction(_))), "{mode}: {:?} {i:#x}", table.name);
            }
        }
        let dynamic = section(&elf, b".dynamic");
        for (i, row) in dynamic.data.as_chunks::<16>().0.iter().enumerate() {
            let tag = u64::from_le_bytes(row[..8].try_into().unwrap());
            if matches!(tag, 0x6fff_fef6 | 0x6fff_fef7 | 30) {
                let mut bad = output.clone();
                bad[dynamic.offset as usize + i * 16 + 8] ^= 1;
                assert!(matches!(verify(&bad), Err(Error::Contradiction(_))));
            }
        }
    }
}

#[test]
#[cfg(target_env = "gnu")]
fn dynamic_module_pairs_and_helper_use_the_frozen_loader() {
    if !Path::new(INTERP).exists() {
        eprintln!("skipping: needs the loader");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let bytes = fs::read(INTERP).unwrap();
    let loader = bald_validate_provider::read(&bytes).unwrap();
    let helper = loader.lookup(b"__tls_get_addr", None).unwrap();
    fs::write(dir.join("ld-linux-x86-64.so.2"), &bytes).unwrap();
    // The loader can use libc's allocator for dynamic TLS. Include libc
    // in the checked dependency order as well as in the runtime fixture.
    let path = Command::new("gcc").arg("-print-file-name=libc.so.6").output().unwrap();
    assert!(path.status.success());
    let libc_bytes = fs::read(String::from_utf8(path.stdout).unwrap().trim()).unwrap();
    let libc = bald_validate_provider::read(&libc_bytes).unwrap();
    fs::write(dir.join("libc.so.6"), &libc_bytes).unwrap();
    for visibility in ["", "static", "__attribute__((visibility(\"hidden\")))"] {
        let (obj, output) = gcc_provider(dir, visibility, "-mtls-dialect=gnu");
        let library = provider_call(&obj, &output, "libtls.so", Binding::Preemptible).unwrap();
        let libraries = [&library, &loader, &libc].map(|library| Dependency { library, as_needed: false });
        let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&libraries) };
        let (input, app) = build(dir, "call read_pair@PLT; mov %eax,%edi; mov $60,%eax; syscall", req);
        let client = validate(&input, &app, req).unwrap();
        assert_eq!(library.tls().writes(), if visibility.is_empty() { 5 } else { 2 });
        assert_eq!(client.provider_calls().len(), 1);
        assert_eq!(client.provider_calls()[0].reference, (0, 1));
        assert_eq!(client.provider_calls()[0].definition, (1, helper.row));
        assert_eq!(client.provider_tls().len(), if visibility.is_empty() { 2 } else { 0 });
        let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
        assert_eq!(status.code(), Some(17));

        // Removing the helper from lookup must fail even with a
        // matching SONAME and the original interpreter path.
        let empty = Library::external(loader.soname(), Vec::new());
        let missing = [libraries[0], Dependency { library: &empty, as_needed: false }, libraries[2]];
        let err = validate(&input, &app, Request { libraries: &missing, ..req }).unwrap_err();
        assert!(matches!(err,Error::Contradiction(msg) if msg.contains("__tls_get_addr")));

        let elf = parse_pie(&output).unwrap();
        let reject = |image: &[u8]| {
            assert!(matches!(
                provider_call(&obj, image, "libtls.so", Binding::Preemptible),
                Err(Error::Contradiction(_))
            ))
        };
        let rel = section(&elf, b".rela.dyn");
        if visibility.is_empty() {
            // Keep each DTPMOD64 site and both DTPOFF64 sites valid
            // individually, but exchange their offset providers.
            let offsets: Vec<_> = rel
                .data
                .as_chunks::<24>()
                .0
                .iter()
                .enumerate()
                .filter_map(|(i, r)| (r[8] == 17).then_some(rel.offset as usize + 24 * i + 12))
                .collect();
            let mut bad = output.clone();
            for byte in 0..4 {
                bad.swap(offsets[0] + byte, offsets[1] + byte);
            }
            reject(&bad);
        }
        for at in [
            rel.offset + 8,
            section(&elf, b".rela.plt").offset + 12,
            section(&elf, b".dynsym").offset + 28,
            section(&elf, b".got").offset + 8,
            section(&elf, b".plt").offset + 18,
        ] {
            let mut bad = output.clone();
            bad[at as usize] ^= 1;
            reject(&bad);
        }
    }
}

#[test]
fn fixed_function_addresses_must_use_their_own_canonical_plt_entry() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 17);
    let lib = a.validate();
    let libraries = [Dependency { library: &lib, as_needed: true }];
    for now in [false, true] {
        let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), now, ..request(&libraries) };
        let input = assemble(
            dir,
            r#"
            .globl _start
            _start:
            movabs $only_a,%rcx
            call *%rcx
            mov $public,%eax
            call *%rax
            mov %eax,%edi
            mov $60,%eax
            syscall
        "#,
        );
        let app = link_as(dir, req, "-no-pie");
        let validate =
            |image: &[u8]| bald_validate::validate_client_fixed(&[&input], image, req, false).map(|(r, _)| r);
        let (report, client) = bald_validate::validate_client_fixed(&[&input], &app, req, false).unwrap();
        assert_eq!((report.fields, report.dynamic_fields), (2, 2));
        for i in client.imports() {
            assert!(i.address.is_some());
            assert_eq!(i.address, i.plt);
        }
        let elf = bald_validate_elf::parse_dynamic_exec(&app).unwrap();
        let symbol = section(&elf, b".dynsym");
        let first = client.imports()[0];
        let second = client.imports()[1];
        for value in [0, second.address.unwrap()] {
            let mut bad = app.clone();
            let at = symbol.offset as usize + 24 * first.row + 8;
            bad[at..at + 8].copy_from_slice(&value.to_le_bytes());
            assert!(matches!(validate(&bad), Err(Error::Contradiction(_))));
        }
        let mut bad = app.clone();
        let at = section(&elf, b".text").offset as usize + 2;
        let public = client.imports().iter().find(|i| i.name == b"public").unwrap();
        bad[at..at + 8].copy_from_slice(&public.address.unwrap().to_le_bytes());
        assert!(matches!(validate(&bad),Err(Error::Contradiction(msg)) if msg.contains("expected target")));
        if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
            let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
            assert_eq!(status.code(), Some(17));
        }
    }
}

#[test]
fn copied_data_must_match_each_provider_object_and_every_use() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
        .text
        .globl run
        .type run,@function
        run: mov $17,%eax
        ret
        .size run,.-run
        .data
        .balign 64
        .globl big,small
        .type big,@object
        big: .long 19
        .size big,4
        .type small,@object
        small: .long 2
        .size small,4
        .section .data.rel.ro,"aw",@progbits
        .balign 16
        .globl ro
        .type ro,@object
        ro: .quad 5,6
        .size ro,16
        .section .rodata,"a",@progbits
        .balign 32
        .globl constant
        .type constant,@object
        constant: .quad 11,12
        .size constant,16
    "#;
    let input = assemble(dir, source);
    run(dir, linker().args(["-shared", "-soname", "libdata.so", "-o", "libdata.so", "input.o"]));
    let bytes = fs::read(dir.join("libdata.so")).unwrap();
    let checked = provider_call(&input, &bytes, "libdata.so", Binding::Preemptible).unwrap();
    let external = bald_validate_provider::read(&bytes).unwrap();
    for (mode, first, library, code) in [
        ("-pie", "mov ro(%rip),%edi", &checked, 37),
        ("-no-pie", "mov $run,%eax; call *%rax; mov %eax,%edi; mov $ro,%eax; add (%rax),%edi", &external, 54),
    ] {
        let deps = [Dependency { library, as_needed: true }];
        let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
        let source = format!(
            r#"
            .globl _start
            _start:
            {first}
            add constant(%rip),%edi
            add big(%rip),%edi
            add small(%rip),%edi
            mov $60,%eax
            syscall
        "#
        );
        let input = assemble(dir, &source);
        let app = link_as(dir, req, mode);
        let validate = if mode == "-pie" { validate_client } else { bald_validate::validate_client_fixed };
        let parse = if mode == "-pie" { parse_pie } else { bald_validate_elf::parse_dynamic_exec };
        let (report, client) = validate(&[&input], &app, req, false).unwrap();
        assert_eq!(report.dynamic_fields, if mode == "-pie" { 4 } else { 5 });
        let image = parse(&app).unwrap();
        let data = section(&image, b".data.rel.ro");
        let bss = section(&image, b".bss");
        assert_eq!((data.align, bss.align), (32, 64));
        let big = client.imports().iter().find(|i| i.name == b"big").unwrap();
        let small = client.imports().iter().find(|i| i.name == b"small").unwrap();
        assert_ne!(big.address, small.address);
        assert!(big.address.unwrap().is_multiple_of(64));
        assert!(big.plt.is_none() && big.got.is_none());
        let dynsym = section(&image, b".dynsym");
        let relas = section(&image, b".rela.dyn");
        let reject = |bad: &[u8]| assert!(matches!(validate(&[&input], bad, req, false), Err(Error::Contradiction(_))));
        for at in [
            data.offset,
            dynsym.offset + big.row as u64 * 24 + 16,
            relas.offset + 8,
            relas.offset + 16,
            section(&image, b".text").offset + 2,
        ] {
            let mut bad = app.clone();
            bad[at as usize] ^= 1;
            reject(&bad);
        }
        let offset = |row: usize| {
            let i =
                relas.data.as_chunks::<24>().0.iter().position(|r| r[12..16] == (row as u32).to_le_bytes()).unwrap();
            relas.offset as usize + 24 * i
        };
        for start in [0, 12] {
            let mut bad = app.clone();
            for byte in start..start + 4 {
                bad.swap(offset(big.row) + byte, offset(small.row) + byte);
            }
            reject(&bad);
        }
        if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
            let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
            assert_eq!(status.code(), Some(code));
        }
    }

    // Ordinary inputs and copies share both writable storage and RELRO.
    // The GNU script puts the copies first in BSS and last in RELRO.
    let deps = [Dependency { library: &checked, as_needed: true }];
    let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
    let input = assemble(
        dir,
        r#"
        .globl _start
        _start:
        mov ro(%rip),%edi
        add big(%rip),%edi
        add small(%rip),%edi
        add local(%rip),%edi
        add scratch(%rip),%edi
        mov $60,%eax
        syscall
        .bss
        .balign 8
        .globl scratch
        scratch: .zero 8
        .section .data.rel.ro,"aw",@progbits
        .balign 8
        .globl local
        local: .quad 5
    "#,
    );
    let app = link_input(dir, req);
    let (report, client) = validate_client(&[&input], &app, req, false).unwrap();
    assert_eq!((report.sections, report.dynamic_fields), (3, 3));
    let image = parse_pie(&app).unwrap();
    let data = section(&image, b".data.rel.ro");
    assert_eq!(data.data[..8], 5u64.to_le_bytes());
    let mut bad = app.clone();
    bad[data.offset as usize + 8] = 1;
    let err = validate_client(&[&input], &bad, req, false).unwrap_err();
    assert!(matches!(err,Error::Contradiction(msg) if msg.contains("padding")));

    // Rewrite the dynamic destination and its loader write to the same
    // address as the ordinary input. The two owners still overlap.
    let row = client.imports().iter().find(|i| i.name == b"ro").unwrap().row;
    let rela = section(&image, b".rela.dyn");
    let offset = rela.data.as_chunks::<24>().0.iter().position(|r| r[12..16] == (row as u32).to_le_bytes()).unwrap();
    let mut bad = app.clone();
    for at in [rela.offset as usize + 24 * offset, section(&image, b".dynsym").offset as usize + 24 * row + 8] {
        bad[at..at + 8].copy_from_slice(&data.addr.to_le_bytes());
    }
    assert!(matches!(validate_client(&[&input], &bad, req, false), Err(Error::Contradiction(_))));
}

#[test]
fn shared_data_can_bind_a_copy_or_an_earlier_definition() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let first = assemble(dir, ".text\nnop\n.data\n.balign 4\n.globl b\n.type b,@object\nb: .long 11\n.size b,4");
    run(dir, linker().args(["-shared", "-soname", "libfirst.so", "-o", "libfirst.so", "input.o"]));
    let bytes = fs::read(dir.join("libfirst.so")).unwrap();
    let earlier = provider_call(&first, &bytes, "libfirst.so", Binding::Preemptible).unwrap();
    for (binding, protected) in [
        (Binding::Preemptible, false),
        (Binding::SymbolicFunctions, false),
        (Binding::Symbolic, false),
        (Binding::Preemptible, true),
    ] {
        let visibility = if protected { r#"__attribute__((visibility("protected")))"# } else { "" };
        let source = format!("{visibility} int a=5,b=7; int sum(void){{return a+b;}}");
        fs::write(dir.join("input.c"), source).unwrap();
        run(
            dir,
            Command::new("gcc").args([
                "-O2",
                "-fno-asynchronous-unwind-tables",
                "-fno-stack-protector",
                "-fPIC",
                "-c",
                "input.c",
            ]),
        );
        let input = fs::read(dir.join("input.o")).unwrap();
        let mut ld = linker();
        match binding {
            Binding::Preemptible => {}
            Binding::Symbolic => {
                ld.arg("-Bsymbolic");
            }
            Binding::SymbolicFunctions => {
                ld.arg("-Bsymbolic-functions");
            }
        }
        run(dir, ld.args(["-shared", "-soname", "libsum.so", "-o", "libsum.so", "input.o"]));
        let image = fs::read(dir.join("libsum.so")).unwrap();
        let library = provider_call(&input, &image, "libsum.so", binding).unwrap();
        let indirect = !protected && binding != Binding::Symbolic;
        assert_eq!(library.preemptible().len(), if indirect { 2 } else { 0 });
        if indirect {
            let elf = parse_pie(&image).unwrap();
            let at = section(&elf, b".rela.dyn").offset as usize;
            let mut bad = image.clone();
            for byte in 12..16 {
                bad.swap(at + byte, at + 24 + byte);
            }
            assert!(provider_call(&input, &bad, "libsum.so", binding).is_err());
            // Even a well-formed LEA of the provider's actual definition
            // would bypass interposition. It is correct under -Bsymbolic.
            let mut bad = image.clone();
            let text = section(&elf, b".text");
            let field = *bald_validate_elf::parse(&input).unwrap().relas.first().unwrap();
            let symbol = bald_validate_elf::parse(&input).unwrap().symbols[field.symbol];
            let target = library.lookup(symbol.name, None).unwrap().symbol.value;
            let at = (text.offset + field.offset) as usize;
            assert_eq!(bad[at - 2], 0x8b);
            bad[at - 2] = 0x8d;
            let disp = i32::try_from(target - text.addr - field.offset - 4).unwrap();
            bad[at..at + 4].copy_from_slice(&disp.to_le_bytes());
            assert!(matches!(provider_call(&input, &bad, "libsum.so", binding), Err(Error::Contradiction(_))));
        }
        let deps =
            [Dependency { library: &earlier, as_needed: false }, Dependency { library: &library, as_needed: true }];
        let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
        let calls = if protected {
            "call sum@PLT; mov %eax,%edi; mov $60,%eax; syscall"
        } else {
            "mov a(%rip),%ebx; mov $23,%ecx; mov %ecx,a(%rip); call sum@PLT; add %ebx,%eax; mov %eax,%edi; mov $60,%eax; syscall"
        };
        let (obj, app) = build(dir, calls, req);
        let client = validate(&obj, &app, req).unwrap();
        assert_eq!(client.provider_data().len(), usize::from(indirect));
        assert_eq!(client.provider_overrides().len(), usize::from(indirect));
        if indirect {
            let data = client.provider_data()[0];
            assert_eq!(data.reference, (1, library.lookup(b"b", None).unwrap().row));
            assert_eq!(data.definition, (0, earlier.lookup(b"b", None).unwrap().row));
            let over = client.provider_overrides()[0];
            assert_eq!(over.reference, (1, library.lookup(b"a", None).unwrap().row));
            assert_eq!(client.imports()[over.executable_row - 1].name, b"a");
        }
        if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
            let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
            let expected = if indirect {
                5 + 23 + 11
            } else if protected {
                5 + 7
            } else {
                5 + 5 + 7
            };
            assert_eq!(status.code(), Some(expected));
        }
    }
}

fn dual_provider(dir: &Path, versions: &str, default: bool) -> Provider {
    named_dual_provider(dir, versions, default, "V2")
}

fn named_dual_provider(dir: &Path, versions: &str, default: bool, current: &str) -> Provider {
    let newest = if default {
        format!(
            r#"
        .globl current
        .type current,@function
        current: mov $2,%eax
        ret
        .symver current,public@@{current},remove
    "#
        )
    } else {
        String::new()
    };
    let obj = assemble(
        dir,
        &format!(
            r#"
        .globl old,only_b,anchor
        .type old,@function
        old: mov $1,%eax
        ret
        .symver old,public@V1,remove
        {newest}
        .type only_b,@function
        only_b: ret
        .type anchor,@function
        anchor: ret
        .symver anchor,required@@{current},remove
        .data
        .long 1
    "#
        ),
    );
    fs::write(dir.join("script"), versions).unwrap();
    let name = "libb.so";
    run(dir, linker().args(["-shared", "-soname", name, "--version-script=script", "-o", name, "input.o"]));
    Provider { object: obj, script: versions.into(), name: name.into(), image: fs::read(dir.join(name)).unwrap() }
}

fn weak_probe(dir: &Path, req: Request<'_>, lld: bool, called: &str, explicit: bool) -> (Vec<u8>, Vec<u8>) {
    let (symbol, target) = if explicit { ("reference", ".symver reference,public@V2") } else { ("public", "") };
    let input = assemble(
        dir,
        &format!(
            r#"
        .globl _start
        .weak {symbol}
        {target}
        _start:
        call {called}@PLT
        mov {symbol}@GOTPCREL(%rip),%rax
        test %rax,%rax
        jz 1f
        call *%rax
        1: mov %eax,%edi
        mov $60,%eax
        syscall
    "#
        ),
    );
    let mut ld = linker();
    if lld {
        ld.arg0("ld.lld");
    }
    (input, link_with(dir, req, "-pie", ld))
}

#[test]
fn weak_version_selection_distinguishes_the_driver_and_loader() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = Provider::build(dir, "a", 1);
    let first = a.validate();
    let bald = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_some();
    for (script, default) in
        [("V1 {}; V2 {};", true), ("V2 {}; V1 {};", true), ("V1 {}; V2 {};", false), ("V2 {}; V1 {};", false)]
    {
        let b = dual_provider(dir, script, default);
        let second = b.validate();
        let external = bald_validate_provider::read(&b.image).unwrap();
        for lld in [false, true] {
            if lld && !bald {
                continue;
            }
            let second = if lld { &external } else { &second };
            for reversed in [false, true] {
                let mut deps = [&first, second].map(|library| Dependency { library, as_needed: true });
                if reversed {
                    deps.reverse();
                }
                let owner = usize::from(!reversed);
                let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
                let driver =
                    if lld { bald_validate_invocation::Driver::Lld } else { bald_validate_invocation::Driver::Gnu };
                let options = Options { driver: Some(driver), ..Options::default() };
                for called in ["only_b", "required"] {
                    let (input, app) = weak_probe(dir, req, lld, called, false);
                    let (_, client) = bald_validate::validate_client_with_layout(&[&input], &app, req, &options)
                        .unwrap_or_else(|e| {
                            panic!("{script} default={default} lld={lld} reversed={reversed} {called}: {e}")
                        });
                    assert_eq!(client.needed(), [owner]);
                    let symbol = client.imports().iter().find(|i| i.name == b"public").unwrap();
                    assert!(symbol.weak);
                    let named = default && (!lld || reversed);
                    assert_eq!(symbol.version, named.then_some(b"V2".as_slice()));
                    let selected = if !named && script.starts_with("V1") {
                        1
                    } else if default {
                        2
                    } else {
                        0
                    };
                    let expected = match selected {
                        1 => second.lookup(b"public", Some(b"V1")),
                        2 => second.lookup(b"public", Some(b"V2")),
                        _ => None,
                    };
                    assert_eq!(symbol.definition, expected.map(|e| (owner, e.row)));
                    if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                        let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                        assert_eq!(status.code(), Some(selected));
                    }
                    if named || called == "required" {
                        // Only the LLD weak-only requirement gets VER_FLG_WEAK.
                        let elf = parse_pie(&app).unwrap();
                        let needs = section(&elf, b".gnu.version_r");
                        let at = needs.offset as usize + 20;
                        assert_eq!(app[at], if lld && called == "only_b" { 2 } else { 0 });
                        for (offset, mask) in
                            [(at, 2), (section(&elf, b".gnu.version").offset as usize + symbol.row * 2, 1)]
                        {
                            let mut bad = app.clone();
                            bad[offset] ^= mask;
                            assert!(matches!(
                                bald_validate::validate_client_with_layout(&[&input], &bad, req, &options),
                                Err(Error::Contradiction(_))
                            ));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn an_earlier_unversioned_definition_can_interpose_a_versioned_reference() {
    // Native GNU ld 2.44 rejects this explicit weak GOT reference.
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let input = assemble(dir, ".globl public\n.type public,@function\npublic: mov $3,%eax; ret");
    run(dir, linker().args(["-shared", "-soname", "liba.so", "-o", "liba.so", "input.o"]));
    let image = fs::read(dir.join("liba.so")).unwrap();
    let a = provider_call(&input, &image, "liba.so", Binding::Preemptible).unwrap();
    let b = dual_provider(dir, "V1 {}; V2 {};", true);
    let b = b.validate();
    for lld in [false, true] {
        let deps = [Dependency { library: &a, as_needed: false }, Dependency { library: &b, as_needed: true }];
        let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
        let (input, app) = weak_probe(dir, req, lld, "only_b", true);
        let driver = if lld { bald_validate_invocation::Driver::Lld } else { bald_validate_invocation::Driver::Gnu };
        let options = Options { driver: Some(driver), ..Options::default() };
        let (_, client) = bald_validate::validate_client_with_layout(&[&input], &app, req, &options).unwrap();
        let public = client.imports().iter().find(|i| i.name == b"public").unwrap();
        assert_eq!(public.version, Some(b"V2".as_slice()));
        assert_eq!(public.definition, Some((0, a.lookup(b"public", None).unwrap().row)));
        if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
            let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
            assert_eq!(status.code(), Some(3));
        }
    }
}

#[test]
fn hidden_merge_object_satisfies_another_units_undefined_reference() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let provider = Provider::build(dir, "a", 1);
    let library = provider.validate();
    let deps = [Dependency { library: &library, as_needed: true }];
    let req = request(&deps);
    // Model two rustc codegen units. The second object's global is
    // inside a pool, so it has no ordinary contiguous section address.
    let strings = assemble(
        dir,
        r#"
.section .rodata.str1.1,"aMS",@progbits,1
.asciz "another"
.globl pooled
.hidden pooled
.type pooled,@object
pooled: .asciz "payload"
.size pooled,.-pooled
"#,
    );
    fs::rename(dir.join("input.o"), dir.join("strings.o")).unwrap();
    let caller = assemble(
        dir,
        r#"
.text
.globl _start
.hidden pooled
_start:
  lea pooled(%rip),%rax
  call only_a@PLT
  ret
"#,
    );
    let mut ld = linker();
    ld.arg("strings.o");
    let output = link_with(dir, req, "-pie", ld);
    let (report, client) = validate_client(&[&strings, &caller], &output, req, false).unwrap();
    assert_eq!((report.fields, client.imports().len()), (2, 1));
    assert_eq!(client.imports()[0].name, b"only_a");
    let image = parse_pie(&output).unwrap();
    let ro = section(&image, b".rodata");
    let text = section(&image, b".text");
    let start = image.entry - text.addr;
    let other = ro.data.windows(8).position(|s| s == b"another\0").unwrap();
    let disp = i32::try_from((ro.addr + other as u64) as i64 - (image.entry + 7) as i64).unwrap();
    let field = (text.offset + start + 3) as usize;
    let mut bad = output.clone();
    bad[field..field + 4].copy_from_slice(&disp.to_le_bytes());
    assert!(
        matches!(validate_client(&[&strings, &caller], &bad, req, false), Err(Error::Contradiction(s)) if s.contains("expected target"))
    );
}

fn leaf(dir: &Path, name: &str, function: u8, data: u8) -> (Vec<u8>, Vec<u8>) {
    let source = format!(
        r#"
        .globl target
        .type target,@function
        target: mov ${function},%eax
        ret
        .size target,.-target
        .data
        .p2align 2
        .globl data
        .type data,@object
        data: .long {data}
        .size data,.-data
    "#
    );
    let obj = assemble(dir, &source);
    run(dir, linker().args(["-shared", "-soname", name, "-o", name, "input.o"]));
    (obj, fs::read(dir.join(name)).unwrap())
}

fn intermediate<'a>(object: &[u8], image: &'a [u8], providers: &[&Library<'_>]) -> Result<Library<'a>, Error> {
    let request = bald_validate_dynsym::Request {
        soname: b"libq.so",
        hashes: HashStyle::Both,
        version_script: None,
        version_symbols: true,
    };
    let deps = bald_validate_dynsym::Dependencies { libraries: providers, as_needed: true, runpath: Some(b"$ORIGIN") };
    let (report, library) = bald_validate::validate_library_with_dependencies(
        &Options::default(),
        &[object],
        image,
        request,
        Binding::Preemptible,
        deps,
    )?;
    assert_eq!(report.dynamic_fields, 2);
    Ok(library)
}

#[test]
fn transitive_plt_and_got_bind_in_breadth_first_order() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (p_obj, p_image) = leaf(dir, "libp.so", 11, 7);
    let p = provider_call(&p_obj, &p_image, "libp.so", Binding::Preemptible).unwrap();
    let (o_obj, o_image) = leaf(dir, "libo.so", 23, 19);
    let o = provider_call(&o_obj, &o_image, "libo.so", Binding::Preemptible).unwrap();
    let object = assemble(
        dir,
        r#"
        .globl caller
        .type caller,@function
        caller:
        push %rcx
        call target@PLT
        mov data@GOTPCREL(%rip),%rcx
        add (%rcx),%eax
        pop %rcx
        ret
        .size caller,.-caller
    "#,
    );
    run(
        dir,
        linker().args([
            "-shared",
            "-soname",
            "libq.so",
            "-o",
            "libq.so",
            "input.o",
            "--enable-new-dtags",
            "-rpath",
            "$ORIGIN",
            "--as-needed",
            "libp.so",
            "libo.so",
        ]),
    );
    let image = fs::read(dir.join("libq.so")).unwrap();
    let q = intermediate(&object, &image, &[&p, &o]).unwrap();
    assert_eq!(q.needed(), &[b"libp.so".as_slice()]);
    assert_eq!(q.imports().len(), 2);
    assert!(matches!(intermediate(&object, &image, &[&o, &p]), Err(Error::Contradiction(_))));
    assert!(intermediate(&object, &image, &[]).is_err());
    let reference = |name: &[u8]| q.imports().iter().find(|i| i.name == name).unwrap().row;
    let input = assemble(dir, ".globl _start\n_start: call caller@PLT; mov %eax,%edi; mov $60,%eax; syscall");
    let direct = Dependency { library: &q, as_needed: true };
    let indirect = Dependency { library: &p, as_needed: true };
    let other = Dependency { library: &o, as_needed: false };
    for (libraries, needed, loaded, winner, status) in [
        (vec![direct, indirect], vec![0], vec![0, 1], 1, 18),
        (vec![indirect, direct], vec![1], vec![1, 0], 0, 18),
        // libp is needed by libq and appears before libo at link time.
        // libo still wins since all direct dependencies load first.
        (vec![direct, indirect, other], vec![0, 2], vec![0, 2, 1], 2, 42),
        (vec![direct, Dependency { as_needed: false, ..indirect }, other], vec![0, 1, 2], vec![0, 1, 2], 1, 18),
    ] {
        let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&libraries) };
        let output = link_input(dir, req);
        let client = validate(&input, &output, req).unwrap();
        assert_eq!(client.needed(), needed);
        assert_eq!(client.loaded(), loaded);
        let caller = client.imports()[0].definition.unwrap().0;
        assert_eq!(caller, needed[0]);
        for (rows, name) in
            [(client.provider_calls(), b"target".as_slice()), (client.provider_data(), b"data".as_slice())]
        {
            let [binding] = rows else { panic!("expected a single provider binding") };
            assert_eq!(binding.reference, (caller, reference(name)));
            assert_eq!(binding.definition, (winner, libraries[winner].library.lookup(name, None).unwrap().row));
        }
        if status == 42 {
            // Even though libo supplies both definitions, the loader
            // still has to open libp to honor libq's DT_NEEDED edge.
            let incomplete = [direct, other];
            let err = validate(&input, &output, Request { libraries: &incomplete, ..req }).unwrap_err();
            assert!(err.to_string().contains("missing transitive provider"), "{err}");
        }
        if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
            let result = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
            assert_eq!(result.code(), Some(status));
        }
    }
    let deps = [direct, indirect];
    let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&deps) };
    let (main, app) = build(
        dir,
        "call caller@PLT; mov %eax,%edi; mov $60,%eax; syscall\n.globl target\n.type target,@function\ntarget: mov $60,%eax; ret\n.size target,.-target",
        req,
    );
    let options = Options { driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
    let (_, client) = bald_validate::validate_client_with_layout(&[&main], &app, req, &options).unwrap();
    assert_eq!(client.loaded(), [0, 1]);
    assert!(client.provider_calls().is_empty());
    assert_eq!(client.provider_data()[0].definition.0, 1);
    assert_eq!(client.provider_overrides()[0].reference, (0, reference(b"target")));
    if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
        let result = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
        assert_eq!(result.code(), Some(67));
    }
    let elf = parse_pie(&image).unwrap();
    let dynsym = section(&elf, b".dynsym");
    let dynamic = section(&elf, b".dynamic");
    let tag = |kind: u8| {
        dynamic.offset as usize + 16 * dynamic.data.as_chunks::<16>().0.iter().position(|r| r[0] == kind).unwrap() + 8
    };
    for offset in [
        tag(1),
        tag(29),
        dynsym.offset as usize + 24 * reference(b"data") + 4,
        section(&elf, b".text").offset as usize + 2,
    ] {
        let mut bad = image.clone();
        bad[offset] ^= 1;
        assert!(matches!(intermediate(&object, &bad, &[&p, &o]), Err(Error::Contradiction(_))), "{offset:#x}");
    }
    for (table, name) in [(b".rela.dyn".as_slice(), b"target".as_slice()), (b".rela.plt", b"data")] {
        let mut bad = image.clone();
        let symbol = section(&elf, table).offset as usize + 12;
        bad[symbol..symbol + 4].copy_from_slice(&(reference(name) as u32).to_le_bytes());
        assert!(intermediate(&object, &bad, &[&p, &o]).is_err());
    }
}

fn versioned_middle<'a>(
    object: &[u8],
    image: &'a [u8],
    leaf: &Library<'_>,
    script: Option<&[u8]>,
) -> Result<Library<'a>, Error> {
    let request = bald_validate_dynsym::Request {
        soname: b"libq.so",
        hashes: HashStyle::Both,
        version_script: script,
        version_symbols: true,
    };
    let deps = bald_validate_dynsym::Dependencies { libraries: &[leaf], as_needed: true, runpath: Some(b"$ORIGIN") };
    let (report, library) = bald_validate::validate_library_with_dependencies(
        &Options::default(),
        &[object],
        image,
        request,
        Binding::Preemptible,
        deps,
    )?;
    assert_eq!(report.dynamic_fields, 1);
    Ok(library)
}

#[test]
fn a_transitive_version_is_required_even_when_an_earlier_definition_wins() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let stale = Provider::build(dir, "b", 3);
    let replacement = stale.validate();
    let supplier = dual_provider(dir, "V1 {}; V2 {};", true);
    let b = supplier.validate();
    let obj = assemble(dir, ".globl public\n.type public,@function\npublic: mov $7,%eax; ret");
    run(dir, linker().args(["-shared", "-soname", "libo.so", "-o", "libo.so", "input.o"]));
    let bytes = fs::read(dir.join("libo.so")).unwrap();
    let o = provider_call(&obj, &bytes, "libo.so", Binding::Preemptible).unwrap();
    let script = b"API { global: caller; local: *; };";
    fs::write(dir.join("api"), script).unwrap();
    for own in [None, Some(script.as_slice())] {
        let mut previous = None;
        for (reference, version, result) in
            [("jmp public@PLT", b"V2".as_slice(), 2), (".symver ref,public@V1\n jmp ref@PLT", b"V1", 1)]
        {
            let input = assemble(
                dir,
                &format!(".globl caller\n.type caller,@function\ncaller: {reference}\n.size caller,.-caller"),
            );
            let mut ld = linker();
            if own.is_some() {
                ld.arg("--version-script=api");
            }
            run(
                dir,
                ld.args([
                    "-shared",
                    "-soname",
                    "libq.so",
                    "-o",
                    "libq.so",
                    "input.o",
                    "--enable-new-dtags",
                    "-rpath",
                    "$ORIGIN",
                    "--as-needed",
                    "libb.so",
                ]),
            );
            let image = fs::read(dir.join("libq.so")).unwrap();
            let q = versioned_middle(&input, &image, &b, own).unwrap();
            let [import] = q.imports() else { panic!("expected a single import") };
            assert_eq!(import.required, Some((b"libb.so".as_slice(), version)));
            assert_eq!(q.lookup(b"caller", None).unwrap().version, own.map(|_| b"API".as_slice()));
            if let Some(old) = previous.as_deref() {
                let err = versioned_middle(&input, old, &b, own).unwrap_err();
                assert!(matches!(&err,Error::Contradiction(s) if s.contains("wrong required version")), "{err}");
            }
            let elf = parse_pie(&image).unwrap();
            let needs = section(&elf, b".gnu.version_r");
            let versions = section(&elf, b".gnu.version");
            for at in [needs.offset + 4, needs.offset + 16, needs.offset + 20, needs.offset + 22, versions.offset + 2] {
                let mut bad = image.clone();
                bad[at as usize] ^= 1;
                assert!(matches!(versioned_middle(&input, &bad, &b, own), Err(Error::Contradiction(_))), "{at:#x}");
            }
            for override_first in [false, true] {
                let libs = [
                    Dependency { library: &q, as_needed: true },
                    Dependency { library: &b, as_needed: true },
                    Dependency { library: &o, as_needed: !override_first },
                ];
                let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), ..request(&libs) };
                let (start, app) = build(dir, "call caller@PLT; mov %eax,%edi; mov $60,%eax; syscall", req);
                let client = validate(&start, &app, req).unwrap();
                let [call] = client.provider_calls() else { panic!("expected a single DSO call") };
                assert_eq!(call.reference, (0, import.row));
                let (winner, value) = if override_first {
                    ((2, o.lookup(b"public", None).unwrap().row), 7)
                } else {
                    ((1, b.lookup(b"public", Some(version)).unwrap().row), result)
                };
                assert_eq!(call.definition, winner);
                let changed = [libs[0], Dependency { library: &replacement, ..libs[1] }, libs[2]];
                let err = validate(&start, &app, Request { libraries: &changed, ..req }).unwrap_err();
                assert!(err.to_string().contains("missing required transitive version"), "{err}");
                if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                    let execute = || Command::new(INTERP).arg(dir.join("app")).env_clear().output().unwrap();
                    assert_eq!(execute().status.code(), Some(value));
                    fs::write(dir.join("libb.so"), &stale.image).unwrap();
                    let failed = execute();
                    assert!(
                        !failed.status.success() && String::from_utf8_lossy(&failed.stderr).contains("not found"),
                        "{failed:?}"
                    );
                    fs::write(dir.join("libb.so"), &supplier.image).unwrap();
                }
            }
            previous = Some(image);
        }
    }
}

#[test]
fn noncall_pc32_denotes_the_canonical_plt_address() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let provider = assemble(
        dir,
        r#"
        .globl public, identity
        .type public,@function
        public: mov $17,%eax
        ret
        .size public,.-public
        .type identity,@function
        identity: mov public@GOTPCREL(%rip),%rax
        ret
        .size identity,.-identity
    "#,
    );
    run(dir, linker().args(["-shared", "-soname", "liba.so", "-o", "liba.so", "input.o"]));
    let image = fs::read(dir.join("liba.so")).unwrap();
    let request_lib = bald_validate_dynsym::Request {
        soname: b"liba.so",
        hashes: HashStyle::Both,
        version_script: None,
        version_symbols: true,
    };
    let (_, lib) = validate_library(&Options::default(), &[&provider], &image, request_lib).unwrap();
    let libraries = [Dependency { library: &lib, as_needed: true }];
    for now in [true, false] {
        let req = Request { search: Some(Search::Runpath(b"$ORIGIN")), now, ..request(&libraries) };
        let input = assemble(
            dir,
            r#"
            .globl _start
            _start: lea public(%rip),%rbx
            call identity@PLT
            cmp %rax,%rbx
            jne 1f
            call *%rbx
            mov %eax,%edi
            jmp 2f
            1: mov $1,%edi
            2:
            mov $60,%eax
            syscall
        "#,
        );
        for mode in ["-pie", "-no-pie"] {
            let bytes = link_as(dir, req, mode);
            let validate = |data: &[u8]| {
                let (_, c) = if mode == "-pie" {
                    validate_client(&[&input], data, req, false)?
                } else {
                    bald_validate::validate_client_fixed(&[&input], data, req, false)?
                };
                let i = c.imports().iter().find(|i| i.name == b"public").unwrap();
                assert_eq!(i.plt, i.address);
                Ok::<_, Error>(i.plt.unwrap())
            };
            let address = validate(&bytes).unwrap();
            let elf =
                if mode == "-pie" { parse_pie(&bytes) } else { bald_validate_elf::parse_dynamic_exec(&bytes) }.unwrap();
            let text = section(&elf, b".text");
            let disp = i32::from_le_bytes(text.data[3..7].try_into().unwrap());
            assert_eq!((text.addr + 7).checked_add_signed(i64::from(disp)), Some(address));
            let mut wrong = bytes.clone();
            wrong[text.offset as usize + 3] ^= 1;
            assert!(matches!(validate(&wrong), Err(Error::Contradiction(_))));
            if cfg!(target_env = "gnu") && Path::new(INTERP).exists() {
                let status = Command::new(INTERP).arg(dir.join("app")).env_clear().status().unwrap();
                assert_eq!(status.code(), Some(17));
            }
        }
    }
}

#[test]
fn ibt_got_stub_and_lazy_split_entry_must_both_be_intact() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let a = Provider::build(dir, "a", 17);
    let lib = a.validate();
    let deps = [Dependency { library: &lib, as_needed: true }];
    let req = request(&deps);
    let input = assemble(
        dir,
        r#"
        .section .note.gnu.property,"a",@note
        .balign 8
        .long 4,16,5
        .asciz "GNU"
        .long 0xc0000002,4,1,0
        .text
        .globl _start
        _start: endbr64
        mov only_a@GOTPCREL(%rip),%rax
        call only_a@PLT
        call public@PLT
        ret"#,
    );
    // GNU ld folds the first call into .plt.got. Bald uses two
    // split entries. Both must land at their own resolved slot.
    let image = link_input(dir, req);
    validate(&input, &image, req).unwrap();
    let elf = parse_pie(&image).unwrap();
    let name = if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_some() { b".plt.sec" } else { b".plt.got" };
    let stub = section(&elf, name.as_slice());
    for i in [0, 6] {
        let mut wrong = image.clone();
        wrong[stub.offset as usize + i] ^= 1;
        assert!(matches!(validate(&input, &wrong, req), Err(Error::Contradiction(_))));
    }
}

#[test]
fn retpoline_plt_checks_thunk_slot_and_push_index() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let a = Provider::build(dir, "a", 17);
    assemble(dir, ".globl _start\n_start: call only_a@PLT\ncall public@PLT\nret");
    for driver in ["ld.bfd", "ld.lld"] {
        for now in [true, false] {
            let mut args = vec![
                driver,
                "--no-fork",
                "--no-incremental",
                "--build-id=none",
                "--hash-style=both",
                "-pie",
                "--dynamic-linker",
                INTERP,
                "-o",
                "app",
                "-z",
                "retpolineplt",
            ];
            if now {
                args.extend(["-z", "now"]);
            }
            args.extend(["input.o", &a.name]);
            run(dir, Command::new(fs::canonicalize(&linker).unwrap()).arg0(driver).args(&args[1..]));
            let capture = |args: &[&str]| {
                bald_validate_invocation::capture(dir, &args.iter().map(Into::into).collect::<Vec<_>>()).unwrap()
            };
            let cmd = capture(&args);
            let data = fs::read(dir.join("app")).unwrap();
            assert_eq!(bald_validate::validate_invocation(&cmd, &data).unwrap().dynamic_fields, 2);
            let elf = parse_pie(&data).unwrap();
            let plt = section(&elf, b".plt");
            for i in if now { [1, 16, 35, 40] } else { [2, 32, 51, 66] } {
                let mut wrong = data.clone();
                wrong[plt.offset as usize + i] ^= 1;
                assert!(matches!(bald_validate::validate_invocation(&cmd, &wrong), Err(Error::Contradiction(_))));
            }
            args.drain(10..12);
            assert!(bald_validate::validate_invocation(&capture(&args), &data).is_err());
        }
    }
}

#[test]
fn removal_of_an_old_alias_only_invalidates_the_compatibility_client() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let both = dual_provider(dir, "V1 {}; V2 {};", true);
    let lib = both.validate();
    let deps = [Dependency { library: &lib, as_needed: true }];
    let req = request(&deps);
    let old = build(dir, ".symver compat,public@V1; call compat@PLT", req);
    let current = build(dir, "call public@PLT", req);
    for ((input, app), version) in [(&old, b"V1"), (&current, b"V2")] {
        let client = validate(input, app, req).unwrap();
        assert_eq!(client.imports()[0].version, Some(version.as_slice()));
    }
    let replacement = Provider::build(dir, "b", 2);
    let lib = replacement.validate();
    let deps = [Dependency { library: &lib, as_needed: true }];
    let req = request(&deps);
    assert!(matches!(validate(&old.0, &old.1, req), Err(Error::Contradiction(_))));
    validate(&current.0, &current.1, req).unwrap();
}
