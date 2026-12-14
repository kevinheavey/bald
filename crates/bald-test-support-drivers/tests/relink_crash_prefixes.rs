//! Check that interrupted cache commits recover the same output as an uncached link.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::collections::BTreeMap;
use std::fs::{self, File, FileTimes};
use std::io::{Read, Write};
use std::os::fd::OwnedFd;
use std::os::unix::fs::symlink;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, UNIX_EPOCH};

use bald_test_support_drivers::output_with_timeout;

const TIMEOUT: Duration = Duration::from_secs(30);

fn run(command: &mut Command, status: i32) -> Output {
    let (output, timed_out) = output_with_timeout(command, TIMEOUT);
    assert!(!timed_out, "{command:?} timed out");
    assert_eq!(output.status.code(), Some(status), "{command:?}\n{}", String::from_utf8_lossy(&output.stderr));
    output
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Link {
    Full,
    Patch,
    Null,
}

impl Link {
    fn from_log(log: &str) -> Self {
        if log.contains("patch-link:") {
            Self::Patch
        } else if log.contains("null-link:") {
            Self::Null
        } else {
            Self::Full
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Route {
    ElfPatch,
    ElfNull,
    PePatch,
}

impl Route {
    fn changed(self) -> usize {
        if matches!(self, Self::ElfNull) { 0 } else { 1 }
    }

    fn expected(self) -> Link {
        if matches!(self, Self::ElfNull) { Link::Null } else { Link::Patch }
    }

    fn pe(self) -> bool {
        matches!(self, Self::PePatch)
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Store<'a> {
    kind: &'a str,
    offset: usize,
    len: usize,
}

fn stores(log: &str) -> Vec<Store<'_>> {
    log.lines()
        .filter_map(|line| {
            let mut words = line.split_ascii_whitespace();
            let kind = match words.next()? {
                "cache-write" => "pwrite",
                "mapped-store" => words.next().unwrap(),
                _ => return None,
            };
            let offset = words.next().unwrap().parse().unwrap();
            let len = words.next().unwrap().parse().unwrap();
            assert!(words.next().is_none(), "{line}");
            Some(Store { kind, offset, len })
        })
        .collect()
}

fn mapped_cut(log: &str) -> (Vec<u8>, Vec<u8>) {
    let line = log.lines().find_map(|line| line.strip_prefix("mapped-cut [")).expect("mapped cut trace");
    let (old, new) = line.strip_suffix(']').unwrap().split_once("] [").unwrap();
    let bytes = |text: &str| text.split(',').map(|byte| u8::from_str_radix(byte.trim(), 16).unwrap()).collect();
    (bytes(old), bytes(new))
}

struct Fixture<'a> {
    root: &'a Path,
    binary: &'a Path,
    work: PathBuf,
    cache: PathBuf,
    route: Route,
    names: Vec<String>,
    outputs: &'static [&'static str],
    objects: [Vec<Vec<u8>>; 2],
}

impl<'a> Fixture<'a> {
    fn new(root: &'a Path, binary: &'a Path, route: Route, files: usize) -> Self {
        let work = root.join("link");
        fs::create_dir(&work).unwrap();
        let names = if files == 1 {
            vec!["input.o".into()]
        } else {
            (0..files).map(|index| format!("part{index}.o")).collect()
        };
        let outputs: &[&str] = if route.pe() { &["out.exe", "out.pdb"] } else { &["out"] };
        let mut objects = [Vec::new(), Vec::new()];
        for (i, name) in names.iter().enumerate() {
            for (version, objects) in objects.iter_mut().enumerate() {
                let value = 42 + 2 * i + version;
                let mut command = if route.pe() {
                    fs::write(work.join("entry.c"), format!("int entry(void) {{ return {value}; }}\n")).unwrap();
                    let mut clang = Command::new("clang");
                    clang.args(["--target=x86_64-pc-windows-msvc", "-g", "-gcodeview", "-O0", "-c", "entry.c"]);
                    clang
                } else {
                    let symbol = if i == 0 { "_start".into() } else { format!("value{i}") };
                    fs::write(work.join("entry.s"), format!(".globl {symbol}\n{symbol}: mov ${value}, %eax\nret\n"))
                        .unwrap();
                    let mut cc = Command::new("cc");
                    cc.args(["-c", "entry.s"]);
                    cc
                };
                run(command.current_dir(&work).arg("-o").arg(name), 0);
                objects.push(fs::read(work.join(name)).unwrap());
            }
        }
        let cache = work.join("cache");
        Self { root, binary, work, cache, route, names, outputs, objects }
    }

    fn reset(&self) {
        // PE debug-directory bytes name the output. Reset one path for every history.
        fs::remove_dir_all(&self.work).unwrap();
        fs::create_dir(&self.work).unwrap();
    }

    fn install(&self, version: usize, stamp: u64) {
        let time = UNIX_EPOCH + Duration::from_secs(1_600_000_000 + stamp);
        let times = FileTimes::new().set_accessed(time).set_modified(time);
        for (name, data) in self.names.iter().zip(&self.objects[version]) {
            let path = self.work.join(name);
            fs::write(&path, data).unwrap();
            File::options().write(true).open(path).unwrap().set_times(times).unwrap();
        }
    }

    fn command(&self) -> Command {
        let mut cmd = if self.route.pe() {
            let mut cmd = Command::new(self.binary);
            cmd.args([
                "/incremental",
                "/entry:entry",
                "/subsystem:console",
                "/nodefaultlib",
                "/debug:full",
                "/timestamp:0",
                "/out:out.exe",
                "/pdb:out.pdb",
            ]);
            cmd
        } else {
            let mut cmd = Command::new(self.root.join("ld.bfd"));
            cmd.args(["-o", "out"]);
            cmd
        };
        cmd.current_dir(&self.work)
            .env_clear()
            .envs([
                ("BALD_THREADS", "1"),
                ("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "0"),
                ("LANG", "C"),
                ("LC_ALL", "C"),
                ("TZ", "UTC"),
            ])
            .env("BALD_CACHE", &self.cache)
            .args(["--no-fork", "--stats"])
            .args(&self.names);
        cmd
    }

    fn link(&self, command: &mut Command, status: i32) -> String {
        String::from_utf8_lossy(&run(command, status).stderr).into_owned()
    }

    fn image(&self) -> Vec<Vec<u8>> {
        self.outputs.iter().map(|name| fs::read(self.work.join(name)).unwrap()).collect()
    }

    fn uncached(&self, version: usize, validator: Option<&Path>) -> Vec<Vec<u8>> {
        self.reset();
        self.install(version, version as u64);
        assert_eq!(Link::from_log(&self.link(self.command().env("BALD_CACHE", "0"), 0)), Link::Full);
        // All subsequent observations must be byte-identical to one of these
        // two images. Validate each distinct image once against both input sets.
        let image = self.image();
        if let Some(binary) = validator {
            for (name, data) in self.names.iter().zip(&self.objects[version]) {
                assert_eq!(fs::read(self.work.join(name)).unwrap(), *data, "link changed {name}");
            }
            let mut command = Command::new(binary);
            command.current_dir(&self.work).arg("out").args(&self.names);
            let good = run(&mut command, 0);
            let expected = format!("verified {} contributions,", self.names.len());
            assert!(good.stdout.starts_with(expected.as_bytes()), "{good:?}");
            self.install(1 - version, 2);
            let stale = run(&mut command, 1);
            let error = String::from_utf8_lossy(&stale.stderr);
            assert!(error.starts_with("contradiction:") && error.contains("unrelocated byte at 0x1 "), "{error}");
        }
        image
    }

    fn seed(&self, oracle: &[Vec<u8>]) {
        self.reset();
        self.install(0, 0);
        assert_eq!(Link::from_log(&self.link(&mut self.command(), 0)), Link::Full);
        assert!(self.image() == oracle, "fresh baseline differs from the uncached link");
        self.install(self.route.changed(), 1);
    }

    fn writer(&self, cut: Option<(usize, usize)>) -> Command {
        let mut command = self.command();
        if self.names.len() == 64 {
            let selector = cut.map_or_else(|| "trace".into(), |(step, prefix)| format!("{step}:{prefix}"));
            command.env("BALD_INTERNAL_TEST_MAPPED_COMMIT", selector);
        } else {
            let (step, prefix) = cut.map_or_else(|| ("-1".into(), 0), |(step, prefix)| (step.to_string(), prefix));
            command
                .env("LD_PRELOAD", self.root.join("prefix.so"))
                .env("CRASH_TEST_CACHE", &self.cache)
                .env("CRASH_TEST_WRITE", step)
                .env("CRASH_TEST_PREFIX", prefix.to_string());
        }
        command
    }

    fn observe(&self, expected: &[Vec<u8>]) -> String {
        let (mut reader, writer) = UnixStream::pair().unwrap();
        reader.set_read_timeout(Some(TIMEOUT)).unwrap();
        std::thread::scope(move |scope| {
            let link = scope.spawn(move || {
                let mut command = self.writer(None);
                command.stdin(OwnedFd::from(writer)).env("LD_PRELOAD", self.root.join("prefix.so"));
                let mode = if self.names.len() == 64 { "mapped" } else { "positional" };
                self.link(command.env("CRASH_TEST_OBSERVE", mode), 0)
            });
            let mut observations = 0;
            let mut marker = [0];
            while reader.read(&mut marker).unwrap() != 0 {
                assert_eq!(marker, [b'?']);
                assert!(self.image() == expected, "partial publication before cache write {observations}");
                observations += 1;
                reader.write_all(b"!").unwrap();
            }
            let log = link.join().unwrap();
            assert_eq!(observations, stores(&log).len());
            eprintln!("{:?}/{}: {observations} concurrent reads", self.route, self.names.len());
            log
        })
    }

    fn restart(&self, expected: &[Vec<u8>]) {
        let log = self.link(&mut self.command(), 0);
        assert_eq!(Link::from_log(&log), Link::Null, "{log}");
        assert!(self.image() == expected, "no-op restart changed the publication");
    }

    fn faults(&self, writes: &[Store<'_>], oracle: &[Vec<Vec<u8>>; 2]) {
        let changed = self.route.changed();
        let mut faults = 0;
        for (step, store) in writes.iter().enumerate() {
            for fault in ["enospc", "short"] {
                if store.len == 1 && fault == "short" {
                    continue;
                }
                self.seed(&oracle[0]);
                let log = self.link(self.writer(Some((step, store.len / 2))).env("CRASH_TEST_FAULT", fault), 0);
                assert!(log.lines().any(|line| line == format!("cache-fault {fault}")), "{log}");
                assert_eq!(stores(&log)[..=step], writes[..=step], "{log}");
                assert!(self.image() == oracle[changed], "{fault} at {step}: invalid publication");
                self.link(&mut self.command(), 0);
                assert!(self.image() == oracle[changed], "{fault} at {step}: invalid recovery");
                self.restart(&oracle[changed]);
                self.install(1 - changed, 2);
                self.link(&mut self.command(), 0);
                assert!(self.image() == oracle[1 - changed], "{fault} at {step}: stale successor");
                faults += 1;
            }
        }
        eprintln!("{:?}: {faults} persistence faults", self.route);
    }

    fn check(&self, validator: Option<&Path>) {
        let route = self.route;
        let files = self.names.len();
        let oracle = [self.uncached(0, validator), self.uncached(1, validator)];
        for (i, name) in self.outputs.iter().enumerate() {
            assert_ne!(oracle[0][i], oracle[1][i], "fixture edit did not affect {name}");
        }
        let changed = route.changed();
        self.seed(&oracle[0]);
        let trace =
            if validator.is_some() { self.observe(&oracle[changed]) } else { self.link(&mut self.writer(None), 0) };
        let writes = stores(&trace);
        assert!(writes.len() >= files.max(2), "{route:?}/{files}: insufficient writes {writes:?}");
        assert_eq!(Link::from_log(&trace), route.expected(), "{route:?}/{files}: {trace}");
        assert!(self.image() == oracle[changed], "{route:?}/{files}: uninterrupted output changed");
        self.restart(&oracle[changed]);
        if validator.is_some() && files == 1 {
            self.faults(&writes, &oracle);
        }

        if files == 63 {
            eprintln!("{route:?}/{files}: positional control passed ({} writes)", writes.len());
            return;
        }
        let steps = if files == 64 { mapped_steps(&writes, &trace, files) } else { (0..writes.len()).collect() };
        let mut counts = BTreeMap::new();
        let mut cuts = 0;
        for step in steps {
            let store = &writes[step];
            let mut mixed = false;
            for prefix in 0..=store.len {
                cuts += 1;
                for retry in [changed, 1 - changed] {
                    self.seed(&oracle[0]);
                    let log = self.link(&mut self.writer(Some((step, prefix))), 86);
                    if !route.pe() {
                        assert!(self.image() == oracle[changed], "{route:?}: stale publication at {step}:{prefix}");
                    }
                    assert_eq!(stores(&log), writes[..=step], "{route:?}: write {step}, cut {prefix}");
                    if files == 64 {
                        let (old, new) = mapped_cut(&log);
                        let torn = [&new[..prefix], &old[prefix..]].concat();
                        assert_eq!(torn.len(), store.len);
                        let cache = fs::read(&self.cache).unwrap();
                        assert_eq!(&cache[store.offset..store.offset + store.len], torn, "{store:?}: prefix {prefix}");
                        mixed |= torn != old && torn != new;
                    }
                    if retry != changed {
                        self.install(retry, if retry == 0 { 0 } else { 2 });
                    }
                    for generation in [retry, 1 - retry] {
                        if generation != retry {
                            self.install(generation, 3);
                        }
                        let recovered = Link::from_log(&self.link(&mut self.command(), 0));
                        for (i, name) in self.outputs.iter().enumerate() {
                            let actual = fs::read(self.work.join(name)).unwrap();
                            assert!(
                                actual == oracle[generation][i],
                                "{route:?}: {recovered:?} produced stale {name} after {store:?}, write {step}, prefix {prefix}, retry {retry}, generation {generation}",
                            );
                        }
                        if generation == retry && !route.pe() {
                            self.restart(&oracle[retry]);
                        }
                        *counts.entry(recovered).or_insert(0) += 1;
                    }
                }
            }
            assert!(files != 64 || mixed, "{store:?}: no cut contained both old and new bytes");
        }
        eprintln!("{route:?}/{files}: {} writes, {cuts} byte cuts, {counts:?} recovery links", writes.len());
    }
}

fn mapped_steps(writes: &[Store<'_>], trace: &str, files: usize) -> Vec<usize> {
    let checksum = writes.iter().position(|store| store.kind == "checksum").expect("checksum store");
    assert_eq!(writes.iter().filter(|store| store.kind == "checksum").count(), 1);
    assert_eq!(writes.iter().filter(|store| store.kind == "identity").count(), 1);
    assert_eq!(writes.last().unwrap().kind, "identity");
    let fields = |index: usize| index < checksum && writes[index].kind == "field" && writes[index].len == 8;
    assert!((0..checksum).filter(|&index| fields(index)).count() >= files);
    let candidates: Vec<usize> = trace
        .lines()
        .filter_map(|line| line.strip_prefix("splittable-field ").map(|index| index.parse().unwrap()))
        .filter(|&index| fields(index))
        .collect();
    assert!(!candidates.is_empty(), "no mapped field changes on both sides of a byte cut");
    vec![candidates[candidates.len() / 2], checksum, writes.len() - 1]
}

fn check(routes: &[(Route, usize)], validator: Option<PathBuf>) {
    let validator = validator.map(|path| path.canonicalize().expect("the selected validator"));
    let binary = PathBuf::from(std::env::var_os("BALD_TEST_LINKER").expect("set BALD_TEST_LINKER"))
        .canonicalize()
        .expect("the selected Bald binary");
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/fixtures/cache-write-prefix.c");
    for &(route, files) in routes {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        symlink(&binary, root.join("ld.bfd")).unwrap();
        run(
            Command::new("cc")
                .current_dir(root)
                .args(["-Wall", "-Wextra", "-Werror", "-O2", "-shared", "-fPIC"])
                .arg(&source)
                .args(["-o", "prefix.so"]),
            0,
        );
        Fixture::new(root, &binary, route, files).check(validator.as_deref());
    }
}

#[test]
#[ignore = "requires a dynamically linked Bald, cc and cross COFF Clang"]
fn positional_cache_write_prefixes() {
    check(&[(Route::ElfPatch, 1), (Route::ElfNull, 1), (Route::PePatch, 1)], None);
}

#[test]
#[ignore = "requires a dynamically linked Bald with the mapped-crash-test feature and cc"]
fn elf_mapped_commit_boundary() {
    check(
        &[(Route::ElfPatch, 63), (Route::ElfPatch, 64)],
        std::env::var_os("BALD_INTERNAL_TEST_VALIDATOR").map(PathBuf::from),
    );
}

#[test]
#[ignore = "requires a dynamically linked ELF Bald, bald-validate and cc"]
fn elf_positional_publication() {
    let validator = std::env::var_os("BALD_INTERNAL_TEST_VALIDATOR").expect("set BALD_INTERNAL_TEST_VALIDATOR");
    check(&[(Route::ElfPatch, 1), (Route::ElfNull, 1)], Some(validator.into()));
}
