//! Carry checked provider imports into a sealed executable's load scope.
//! Reading just the external export surface would lose the wrapper's edges.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, Options, validate_client, validate_library_with_dependencies};
use bald_validate_capture::{Record, Replay, replay};
use bald_validate_client::{Dependency, Request, Search};
use bald_validate_dynsym::{Binding, Dependencies, HashStyle, Library};
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

const INTERP: &str = "/lib64/ld-linux-x86-64.so.2";

fn link(dir: &Path, out: &str, source: &str, args: &[&str]) -> Replay {
    let asm = format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n");
    fs::write(dir.join("one.s"), asm).unwrap();
    assert!(Command::new("as").current_dir(dir).args(["--64", "-o", "one.o", "one.s"]).status().unwrap().success());
    let driver = dir.join("ld.bfd");
    let mut argv = vec!["--no-fork", "--no-incremental", "--stats", "--build-id=none", "--hash-style=both", "-o", out];
    if out == "app" {
        argv.extend(["-pie", "-e", "_start", "--dynamic-linker", INTERP]);
    } else {
        argv.extend(["-shared", "-soname", out]);
    }
    argv.push("one.o");
    argv.extend(args);
    let record =
        Record { cwd: dir.into(), argv: argv.iter().map(|s| s.to_string()).collect(), environment: Default::default() };
    let prepared = record.prepare(&driver).unwrap();
    let result = Command::new(driver).current_dir(dir).args(argv).env_clear().output().unwrap();
    let log = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success() && log.contains("startup:"), "{log}");
    let frozen = dir.join("frozen");
    let pin = prepared.seal(&frozen).unwrap();
    let captured = replay(&frozen, &pin).unwrap();
    fs::remove_dir_all(frozen).unwrap();
    assert_eq!(fs::read(dir.join(out)).unwrap(), captured.image);
    captured
}

fn library<'a>(image: &'a [u8], capture: &Replay, deps: &[&Library<'_>]) -> Result<Library<'a>, Error> {
    let cmd = &capture.invocation;
    assert!(cmd.shared && cmd.no_incremental && !cmd.legacy_rpath);
    let request = bald_validate_input::hosted::library_request(cmd).unwrap();
    let (object, providers) = cmd.inputs.split_first().unwrap();
    assert_eq!(providers.len(), deps.len());
    assert!(providers.iter().all(|p| p.state.as_needed));
    let dependencies =
        Dependencies { libraries: deps, as_needed: true, runpath: cmd.rpath.as_deref().map(str::as_bytes) };
    validate_library_with_dependencies(
        &Options::default(),
        &[&object.bytes],
        image,
        request,
        Binding::Preemptible,
        dependencies,
    )
    .map(|(_, library)| library)
}

// Exchange the two call destinations and their JUMP_SLOT symbol
// indices together. Then ask for RIGHT's target rather than LEFT's.
// All addresses, dynamic rows and version definitions remain usable.
fn alternate(wrapper: &Replay, deps: &[&Library<'_>], verified: &Library<'_>) -> (Vec<u8>, Vec<u8>) {
    let image = &wrapper.image;
    let elf = bald_validate_elf::parse_pie(image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap();
    let text = section(b".text");
    let relas = section(b".rela.plt");
    let versions = section(b".gnu.version");
    let mut alternate = image.clone();
    let sites = [1usize, 8];
    let targets = sites.map(|site| {
        assert_eq!(text.data[site], 0xe8);
        let d = i32::from_le_bytes(text.data[site + 1..site + 5].try_into().unwrap());
        (text.addr as i64) + site as i64 + 5 + i64::from(d)
    });
    assert_ne!(targets[0], targets[1]);
    assert_eq!(relas.size, 48);
    for (i, site) in sites.into_iter().enumerate() {
        let at = text.offset as usize + site + 1;
        let delta = i32::try_from(targets[1 - i] - text.addr as i64 - site as i64 - 5).unwrap();
        alternate[at..at + 4].copy_from_slice(&delta.to_le_bytes());
    }
    let err = library(&alternate, wrapper, deps).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("expected target")), "{err:?}");
    for i in 0..2 {
        let slot = relas.offset as usize + 24 * i + 12;
        let other = 24 * (1 - i) + 12;
        alternate[slot..slot + 4].copy_from_slice(&relas.data[other..other + 4]);
    }
    library(&alternate, wrapper, deps).unwrap();
    let offset =
        |name: &[u8]| versions.offset as usize + 2 * verified.imports().iter().find(|i| i.name == name).unwrap().row;
    let target = offset(b"target");
    let bonus = offset(b"bonus");
    let mut wrong = alternate.clone();
    wrong[target..target + 2].copy_from_slice(&image[bonus..bonus + 2]);
    assert_ne!(wrong, alternate);
    let err = library(&wrong, wrapper, deps).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong shared import metadata")), "{err:?}");
    (alternate, wrong)
}

fn run(dir: &Path, want: i32) {
    for now in [false, true] {
        let mut cmd = Command::new(dir.join("app"));
        cmd.env_clear();
        if now {
            cmd.env("LD_BIND_NOW", "1");
        }
        let result = cmd.output().unwrap();
        assert_eq!(result.status.code(), Some(want), "{result:?}");
    }
}

#[test]
#[ignore = "requires GNU as, glibc and Bald"]
fn versioned_wrapper_uses_eligible_provider_across_reorders() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let driver = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    symlink(driver, dir.join("ld.bfd")).unwrap();
    fs::write(dir.join("map"), "LEFT { global: target; };").unwrap();
    let a = link(
        dir,
        "liba.so",
        ".globl target; .type target,@function; target: mov $10,%eax; ret; .size target,.-target",
        &["--version-script=map"],
    );
    fs::write(dir.join("map"), "RIGHT { global: target; bonus; };").unwrap();
    let b = link(
        dir,
        "libb.so",
        r#"
.globl target
.type target,@function
target: mov $20,%eax; ret
.size target,.-target
.globl bonus
.type bonus,@function
bonus: mov $3,%eax; ret
.size bonus,.-bonus
"#,
        &["--version-script=map"],
    );
    let left = library(&a.image, &a, &[]).unwrap();
    let right = library(&b.image, &b, &[]).unwrap();
    for reverse in [false, true] {
        let (first, second, deps) =
            if reverse { ("libb.so", "liba.so", [&right, &left]) } else { ("liba.so", "libb.so", [&left, &right]) };
        let wrapper = link(
            dir,
            "libwrap.so",
            r#"
.globl wrap
.type wrap,@function
wrap:
push %rbx
call target@PLT
mov %eax,%ebx
call bonus@PLT
sub %eax,%ebx
mov %ebx,%eax
pop %rbx
ret
.size wrap,.-wrap
"#,
            &["--enable-new-dtags", "-rpath", "$ORIGIN", "--as-needed", first, second],
        );
        let images = if reverse { [&b.image, &a.image] } else { [&a.image, &b.image] };
        for (input, image) in wrapper.invocation.inputs[1..].iter().zip(images) {
            assert_eq!(input.bytes.as_ref(), image);
        }
        let verified = library(&wrapper.image, &wrapper, &deps).unwrap();
        assert_eq!(
            verified.needed(),
            if reverse { vec![b"libb.so".as_slice()] } else { vec![b"liba.so".as_slice(), b"libb.so"] }
        );
        for retain in [false, true] {
            let flag = if retain { "--no-as-needed" } else { "--as-needed" };
            let app = link(
                dir,
                "app",
                ".globl _start; _start: call wrap@PLT; mov %eax,%edi; mov $60,%eax; syscall",
                &[
                    "--enable-new-dtags",
                    "-rpath",
                    "$ORIGIN",
                    "--as-needed",
                    "libwrap.so",
                    flag,
                    "libb.so",
                    "--as-needed",
                    "liba.so",
                ],
            );
            let inputs = &app.invocation.inputs;
            assert_eq!(inputs.len(), 4);
            for (input, image) in inputs[1..].iter().zip([&wrapper.image, &b.image, &a.image]) {
                assert_eq!(input.bytes.as_ref(), image);
            }
            let libraries = [&verified, &right, &left];
            let candidates: Vec<_> = inputs[1..]
                .iter()
                .zip(libraries)
                .map(|(input, library)| Dependency { library, as_needed: input.state.as_needed })
                .collect();
            let request = Request {
                libraries: &candidates,
                interpreter: Some(INTERP.as_bytes()),
                search: Some(Search::Runpath(b"$ORIGIN")),
                hashes: HashStyle::Both,
                now: false,
                legacy_dtags: false,
            };
            let (_, client) = validate_client(&[&inputs[0].bytes], &app.image, request, false).unwrap();
            let needed = if retain { vec![0, 1] } else { vec![0] };
            assert_eq!(client.needed(), needed);
            let expected = if reverse {
                vec![0, 1]
            } else if retain {
                vec![0, 1, 2]
            } else {
                vec![0, 2, 1]
            };
            assert_eq!(client.loaded(), expected);
            assert_eq!(verified.imports().len(), 2);
            assert_eq!(client.provider_calls().len(), 2);
            for import in verified.imports() {
                let winner = if reverse || import.name == b"bonus" { 1 } else { 2 };
                let provider = libraries[winner];
                let version = if winner == 1 { b"RIGHT".as_slice() } else { b"LEFT".as_slice() };
                assert_eq!(import.required, Some((provider.soname(), version)));
                let row = provider.lookup(import.name, Some(version)).unwrap().row;
                let binding = client.provider_calls().iter().find(|c| c.reference == (0, import.row)).unwrap();
                assert_eq!(binding.definition, (winner, row));
            }
            run(dir, if reverse { 17 } else { 7 });
            if !reverse && retain {
                // libb loads before liba. Its target is not a candidate
                // for LEFT even though it is present in the search scope.
                let incomplete = Request { libraries: &candidates[..2], ..request };
                let err = validate_client(&[&inputs[0].bytes], &app.image, incomplete, false).unwrap_err();
                assert!(err.to_string().contains("missing transitive provider"), "{err:?}");
                let (other, wrong) = alternate(&wrapper, &deps, &verified);
                fs::write(dir.join("libwrap.so"), &other).unwrap();
                run(dir, 7);
                fs::write(dir.join("libwrap.so"), &wrong).unwrap();
                run(dir, 17);
                fs::write(dir.join("libwrap.so"), &wrapper.image).unwrap();
            }
        }
    }
}

#[test]
#[ignore = "requires GNU as, glibc and Bald"]
fn diamond_search_and_version_binding_follow_distinct_loader_rules() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let driver = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    symlink(driver, dir.join("ld.bfd")).unwrap();
    let sandbox = dir.join("runtime");
    let plugins = sandbox.join("plugins");
    let private = plugins.join("private");
    fs::create_dir_all(&private).unwrap();
    let leaf = "libbald_leaf.so";
    let early = "libbald_early.so";
    let wrappers = ["libbald_first.so", "libbald_second.so"];
    fs::write(dir.join("map"), "LEAF_1 { global: target; };").unwrap();
    let definition =
        |value| format!(".globl target; .type target,@function; target: mov ${value},%eax; ret; .size target,.-target");
    // Two providers have identical SONAME and symbol spelling. Only
    // the private one satisfies the wrappers' version requirements.
    let shadow = sandbox.join("shadow");
    fs::create_dir(&shadow).unwrap();
    fs::write(dir.join("other.map"), "LEAF_2 { global: target; };").unwrap();
    let stale = link(dir, leaf, &definition(17), &["--version-script=other.map"]);
    let outdated = library(&stale.image, &stale, &[]).unwrap();
    fs::copy(dir.join(leaf), shadow.join(leaf)).unwrap();
    // Two compatible leaves can have the same public rows but different
    // implementations. Check the actual file selected as well as the result.
    let other = sandbox.join("other");
    fs::create_dir(&other).unwrap();
    symlink(dir.join("ld.bfd"), other.join("ld.bfd")).unwrap();
    fs::copy(dir.join("map"), other.join("map")).unwrap();
    let alternate = link(&other, leaf, &definition(13), &["--version-script=map"]);
    library(&alternate.image, &alternate, &[]).unwrap();
    let a = link(dir, leaf, &definition(7), &["--version-script=map"]);
    let b = link(dir, early, &definition(19), &[]);
    let owner = library(&a.image, &a, &[]).unwrap();
    let interposer = library(&b.image, &b, &[]).unwrap();
    fs::copy(dir.join(leaf), private.join(leaf)).unwrap();
    fs::copy(dir.join(early), plugins.join(early)).unwrap();

    for (legacy, own_path) in [(true, false), (false, false), (false, true)] {
        let mut args = vec!["--as-needed", leaf];
        if own_path {
            args.extend(["--enable-new-dtags", "-rpath", "$ORIGIN/private"]);
        }
        let build = |name, func| {
            let code = format!(".globl {func}; .type {func},@function; {func}: jmp target@PLT; .size {func},.-{func}");
            let image = link(dir, name, &code, &args);
            fs::copy(dir.join(name), plugins.join(name)).unwrap();
            image
        };
        let first = build(wrappers[0], "first");
        let second = build(wrappers[1], "second");
        let one = library(&first.image, &first, &[&owner]).unwrap();
        let two = library(&second.image, &second, &[&owner]).unwrap();
        for wrapper in [&one, &two] {
            assert_eq!(wrapper.needed(), [leaf.as_bytes()]);
            assert_eq!(wrapper.imports()[0].required, Some((leaf.as_bytes(), b"LEAF_1".as_slice())));
        }
        for retained in [false, true] {
            let path = "$ORIGIN/plugins:$ORIGIN/plugins/private";
            let dtags = if legacy { "--disable-new-dtags" } else { "--enable-new-dtags" };
            let flag = if retained { "--no-as-needed" } else { "--as-needed" };
            let app = link(
                dir,
                "app",
                ".globl _start; _start: call first@PLT; mov %eax,%ebx; call second@PLT; lea (%rbx,%rax),%edi; mov $60,%eax; syscall",
                &[dtags, "-rpath", path, flag, early, "--as-needed", wrappers[0], wrappers[1], leaf],
            );
            let inputs = &app.invocation.inputs;
            let deps: Vec<_> = inputs[1..]
                .iter()
                .zip([&interposer, &one, &two, &owner])
                .map(|(p, library)| Dependency { library, as_needed: p.state.as_needed })
                .collect();
            let tag = if legacy { Search::Rpath(path.as_bytes()) } else { Search::Runpath(path.as_bytes()) };
            let request = Request {
                libraries: &deps,
                interpreter: Some(INTERP.as_bytes()),
                search: Some(tag),
                hashes: HashStyle::Both,
                now: false,
                legacy_dtags: false,
            };
            let (_, client) = validate_client(&[&inputs[0].bytes], &app.image, request, false).unwrap();
            assert_eq!(client.needed(), if retained { vec![0, 1, 2] } else { vec![1, 2] });
            assert_eq!(client.loaded(), if retained { vec![0, 1, 2, 3] } else { vec![1, 2, 3] });
            let winner = if retained { 0 } else { 3 };
            let row = deps[winner].library.lookup(b"target", None).unwrap().row;
            assert_eq!(client.provider_calls().len(), 2);
            for (binding, from) in client.provider_calls().iter().zip([1, 2]) {
                assert_eq!(binding.reference, (from, deps[from].library.imports()[0].row));
                assert_eq!(binding.definition, (winner, row));
            }
            let wrong = if legacy { Search::Runpath(path.as_bytes()) } else { Search::Rpath(path.as_bytes()) };
            assert!(
                validate_client(&[&inputs[0].bytes], &app.image, Request { search: Some(wrong), ..request }, false)
                    .is_err()
            );
            let mut stale = deps.clone();
            stale[3].library = &outdated;
            let result =
                validate_client(&[&inputs[0].bytes], &app.image, Request { libraries: &stale, ..request }, false);
            let error = result.err().unwrap();
            assert!(
                matches!(&error,Error::Contradiction(s) if s.contains("missing required transitive version")),
                "{error}"
            );

            fs::copy(dir.join("app"), sandbox.join("app")).unwrap();
            // DT_RPATH precedes LD_LIBRARY_PATH, DT_RUNPATH follows it.
            // A version check fails even if an interposer would handle the call.
            let out = Command::new(sandbox.join("app")).env_clear().env("LD_LIBRARY_PATH", &shadow).output().unwrap();
            if legacy {
                assert_eq!(out.status.code(), Some(if retained { 38 } else { 14 }));
            } else {
                let why = String::from_utf8_lossy(&out.stderr);
                assert_ne!(out.status.code(), Some(if retained { 38 } else { 14 }));
                assert!(why.contains("LEAF_1") && why.contains("shadow/libbald_leaf.so"), "{why}");
            }
            let exe = sandbox.join("app");
            let listing = Command::new(INTERP)
                .arg("--list")
                .arg(&exe)
                .env_clear()
                .env("LD_LIBRARY_PATH", &other)
                .output()
                .unwrap();
            assert!(listing.status.success(), "{listing:?}");
            let lines = String::from_utf8(listing.stdout).unwrap();
            let paths: Vec<_> = lines
                .lines()
                .filter_map(|line| {
                    let (name, location) = line.trim().split_once(" => ")?;
                    (name == leaf).then(|| location.rsplit_once(" (0x").unwrap().0)
                })
                .collect();
            assert_eq!(paths.len(), 1, "{lines}");
            let (root, expected) = if legacy { (&private, &a.image) } else { (&other, &alternate.image) };
            assert_eq!(fs::canonicalize(paths[0]).unwrap(), fs::canonicalize(root.join(leaf)).unwrap());
            assert_eq!(&fs::read(paths[0]).unwrap(), expected);
            let result = Command::new(exe).env_clear().env("LD_LIBRARY_PATH", &other).status().unwrap();
            assert_eq!(
                result.code(),
                Some(if retained {
                    38
                } else if legacy {
                    14
                } else {
                    26
                })
            );
            if legacy || own_path {
                run(&sandbox, if retained { 38 } else { 14 });
            } else {
                // DT_RUNPATH is direct-only. Even an earlier interposer cannot
                // supply the missing DT_NEEDED edge and version definition.
                let out = Command::new(sandbox.join("app")).env_clear().output().unwrap();
                assert_eq!(out.status.code(), Some(127));
                assert!(String::from_utf8_lossy(&out.stderr).contains(leaf));
            }
        }
    }
}
