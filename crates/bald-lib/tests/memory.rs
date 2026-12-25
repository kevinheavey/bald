//! Links that take their inputs from memory, leave their output there, or both.
#![cfg(unix)]
use bald_lib::{
    ElfOptions, ElfOutput, ErrorKind, LinkInput, LinkOptions, LinkRequest, LinkTarget, MemoryInput, WasmOptions, link,
    link_to_memory,
};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::Command;

const X86_64: &str = "x86_64-unknown-linux-gnu";

/// Exits with the status `answer` returns.
const START: &str = "int answer(void);
void _start(void) { long status = answer(); __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(status)); for (;;) {} }
";

fn compiler() -> PathBuf {
    let homebrew = Path::new("/opt/homebrew/opt/llvm/bin/clang");
    if homebrew.is_file() { homebrew.to_owned() } else { PathBuf::from("clang") }
}

fn compile(directory: &Path, target: &str, name: &str, source: &str) -> Option<Vec<u8>> {
    let output = directory.join(name);
    let input = output.with_extension("c");
    std::fs::write(&input, source).unwrap();
    let compiled = Command::new(compiler())
        .args(["-target", target, "-c", "-O1", "-ffreestanding", "-fno-stack-protector", "-fPIC", "-g"])
        .arg(&input)
        .arg("-o")
        .arg(&output)
        .output();
    match compiled {
        Ok(result) if result.status.success() => Some(std::fs::read(output).unwrap()),
        other => {
            eprintln!("skipping: {target}: compiler target unavailable: {other:?}");
            None
        }
    }
}

fn archive(directory: &Path, name: &str, member: &str) -> Option<Vec<u8>> {
    let output = directory.join(name);
    match Command::new("ar").arg("crs").arg(&output).arg(directory.join(member)).status() {
        Ok(status) if status.success() => Some(std::fs::read(output).unwrap()),
        other => {
            eprintln!("skipping: ar unavailable: {other:?}");
            None
        }
    }
}

fn memory(name: impl Into<PathBuf>, bytes: &[u8]) -> LinkInput {
    LinkInput::Memory(MemoryInput::new(name, bytes.to_vec()))
}

fn elf(kind: ElfOutput) -> LinkTarget {
    let mut options = ElfOptions::default();
    options.kind = kind;
    LinkTarget::Elf(options)
}

fn options() -> LinkOptions {
    LinkOptions::default().with_max_threads(NonZeroUsize::new(2).unwrap())
}

/// Every entry below `directory`, with its contents.
fn contents(directory: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut entries: Vec<_> = std::fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .map(|path| (path.clone(), std::fs::read(&path).unwrap()))
        .collect();
    entries.sort();
    entries
}

#[test]
fn memory_and_file_links_make_the_same_image() {
    let sources = tempfile::tempdir().unwrap();
    let sources = sources.path();
    let Some(start) = compile(sources, X86_64, "start.o", START) else { return };
    compile(sources, X86_64, "answer.o", "int answer(void) { return 42; }\n").unwrap();
    compile(sources, X86_64, "extra.o", "int extra_data[3000] = {1}; int extra(void) { return extra_data[2]; }\n");
    let (Some(answer), Some(extra)) =
        (archive(sources, "libanswer.a", "answer.o"), archive(sources, "libextra.a", "extra.o"))
    else {
        return;
    };

    // Nothing in this directory may be read, replaced or added.
    let decoys = tempfile::tempdir().unwrap();
    let decoys = decoys.path();
    for name in ["program", "start.o", "libanswer.a"] {
        std::fs::write(decoys.join(name), "not an input").unwrap();
    }
    let before = contents(decoys);
    let outputs = tempfile::tempdir().unwrap();
    for kind in [ElfOutput::Executable, ElfOutput::Pie, ElfOutput::Shared] {
        let file_output = outputs.path().join("from-files");
        let files = [
            LinkInput::File(sources.join("start.o")),
            LinkInput::File(sources.join("libanswer.a")),
            LinkInput::WholeArchive(sources.join("libextra.a")),
        ];
        link(&LinkRequest::new(&file_output, elf(kind), files.clone()), &options()).unwrap();
        let expected = std::fs::read(&file_output).unwrap();

        let held = [
            memory(decoys.join("start.o"), &start),
            memory(decoys.join("libanswer.a"), &answer),
            LinkInput::WholeArchiveMemory(MemoryInput::new(decoys.join("libextra.a"), extra.clone())),
        ];
        let image = link_to_memory(&LinkRequest::new(decoys.join("program"), elf(kind), held.clone()), &options());
        assert!(*image.unwrap() == *expected, "{kind:?}: memory to memory");
        assert_eq!(contents(decoys), before);

        let image = link_to_memory(&LinkRequest::new(decoys.join("program"), elf(kind), files), &options()).unwrap();
        assert!(*image == *expected, "{kind:?}: files to memory");
        assert_eq!(contents(decoys), before);

        let output = outputs.path().join("from-memory");
        link(&LinkRequest::new(&output, elf(kind), held), &options()).unwrap();
        assert!(std::fs::read(&output).unwrap() == expected, "{kind:?}: memory to a file");
        assert_eq!(contents(decoys), before);

        if cfg!(all(target_os = "linux", target_arch = "x86_64")) && kind == ElfOutput::Executable {
            assert_eq!(Command::new(&output).status().unwrap().code(), Some(42));
        }
    }
    let names: Vec<_> = contents(outputs.path()).into_iter().map(|(path, _)| path).collect();
    assert_eq!(names, ["from-files", "from-memory"].map(|name| outputs.path().join(name)), "no relink cache");
}

/// The parser reads aligned tables in place, and transcodes 32-bit and
/// big-endian objects first.
#[test]
fn any_alignment_class_and_byte_order_links() {
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    // One object small enough for the loader to read, one it would map.
    for size in [10, 1 << 20] {
        let source = format!("int table[{size}] = {{1, 2, 3}};\nint *_start(void) {{ return table; }}\n");
        for target in [X86_64, "i386-unknown-linux-gnu", "s390x-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
            let Some(object) = compile(directory, target, "object.o", &source) else { continue };
            let output = directory.join("expected");
            let file = LinkInput::File(directory.join("object.o"));
            link(&LinkRequest::new(&output, elf(ElfOutput::Executable), [file]), &options()).unwrap();
            let expected = std::fs::read(output).unwrap();
            for skew in 0..8 {
                let mut bytes = vec![0; skew];
                bytes.extend(&object);
                let input = LinkInput::Memory(MemoryInput::new("object.o", Skewed(bytes, skew)));
                let image = link_to_memory(&LinkRequest::new("out", elf(ElfOutput::Executable), [input]), &options())
                    .unwrap_or_else(|error| panic!("{target}, {size}, {skew}: {error:#}"));
                assert!(*image == *expected, "{target}, {size}, {skew}");
            }
        }
    }
}

struct Skewed(Vec<u8>, usize);
impl AsRef<[u8]> for Skewed {
    fn as_ref(&self) -> &[u8] {
        &self.0[self.1..]
    }
}

#[test]
fn a_linked_library_can_be_the_next_links_input() {
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let Some(answer) = compile(directory, X86_64, "answer.o", "int answer(void) { return 42; }\n") else { return };
    let start = compile(directory, X86_64, "start.o", START).unwrap();
    let request = LinkRequest::new("libanswer.so", elf(ElfOutput::Shared), [memory("answer.o", &answer)]);
    let library = link_to_memory(&request, &options()).unwrap();
    // Names that would read as an option or a response file are inputs too.
    let inputs = [memory("-start.o", &start), LinkInput::Memory(MemoryInput::new("@libanswer.so", library))];
    let image = link_to_memory(&LinkRequest::new("program", elf(ElfOutput::Pie), inputs), &options()).unwrap();
    assert!(image.windows(14).any(|window| window == b"@libanswer.so\0"), "DT_NEEDED");
}

#[test]
fn memory_objects_link_with_libraries_on_disk() {
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let Some(start) = compile(directory, X86_64, "start.o", START) else { return };
    compile(directory, X86_64, "answer.o", "int answer(void) { return 42; }\n").unwrap();
    if archive(directory, "libanswer.a", "answer.o").is_none() {
        return;
    }
    let inputs = [memory("start.o", &start), LinkInput::Library("answer".into())];
    let request = LinkRequest::new("program", elf(ElfOutput::Executable), inputs).with_library_path(directory);
    let image = link_to_memory(&request, &options()).unwrap();
    assert!(image.starts_with(b"\x7fELF"));
}

/// A linker script in memory names inputs that are files, or in memory too.
#[test]
fn a_script_in_memory_is_an_input() {
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let Some(start) = compile(directory, X86_64, "start.o", START) else { return };
    compile(directory, X86_64, "answer.o", "int answer(void) { return 42; }\n").unwrap();
    let script = format!("INPUT({})\n", directory.join("answer.o").display());
    let request = |script: &str| {
        let inputs = [memory("held/start.o", &start), memory("held/inputs.ld", script.as_bytes())];
        LinkRequest::new("program", elf(ElfOutput::Executable), inputs)
    };
    let image = link_to_memory(&request(&script), &options()).unwrap();
    let files = ["start.o", "answer.o"].map(|name| LinkInput::File(directory.join(name)));
    let expected = link_to_memory(&LinkRequest::new("program", elf(ElfOutput::Executable), files), &options()).unwrap();
    assert!(*image == *expected);
    let error = link_to_memory(&request("INPUT(\n"), &options()).unwrap_err();
    assert!(format!("{error:#}").contains("held/inputs.ld"), "{error:#}");
}

#[test]
fn failures_name_the_input_and_leave_later_links_working() {
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let Some(start) = compile(directory, X86_64, "start.o", START) else { return };
    let answer = compile(directory, X86_64, "answer.o", "int answer(void) { return 42; }\n").unwrap();
    let existing = directory.join("program");
    std::fs::write(&existing, "an earlier program").unwrap();
    let request = |inputs: Vec<LinkInput>| LinkRequest::new(&existing, elf(ElfOutput::Executable), inputs);
    let fail = |inputs, kind| {
        let error = link_to_memory(&request(inputs), &options()).unwrap_err();
        assert_eq!(error.kind(), kind, "{error:#}");
        // GNU ld's rule for a failed link's output is about a file it writes.
        assert_eq!(std::fs::read(&existing).unwrap(), b"an earlier program");
        format!("{error:#}")
    };
    let undefined = fail(vec![memory("held/start.o", &start)], ErrorKind::SymbolResolution);
    assert!(undefined.contains("answer") && undefined.contains("held/start.o"), "{undefined}");
    let truncated = fail(vec![memory("cut.o", &start[..100])], ErrorKind::InvalidInput);
    assert!(truncated.contains("cut.o"), "{truncated}");
    let missing = fail(vec![memory("start.o", &start), LinkInput::File("absent.o".into())], ErrorKind::Environment);
    assert!(missing.contains("absent.o"), "{missing}");
    let twice = fail(vec![memory("a.o", &start), memory("a.o", &answer)], ErrorKind::InvalidInvocation);
    assert!(twice.contains("a.o"), "{twice}");
    // Another format is refused just as it is in a file.
    if let Some(macho) = compile(directory, "arm64-apple-macos13", "macho.o", "int f(void) { return 0; }\n") {
        let path = directory.join("macho.o");
        let output = directory.join("refused");
        let file = LinkRequest::new(output, elf(ElfOutput::Executable), [LinkInput::File(path.clone())]);
        let expected = link(&file, &options()).unwrap_err();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(fail(vec![memory(&path, &macho)], expected.kind()), format!("{expected:#}"));
    }

    let good = request(vec![memory("start.o", &start), memory("answer.o", &answer)]);
    let expected = link_to_memory(&good, &options()).unwrap();
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| assert!(*link_to_memory(&good, &options()).unwrap() == *expected));
        }
    });
}

#[test]
fn unsupported_requests_are_refused() {
    let object = || vec![memory("object.o", b"")];
    let refuse = |result: bald_lib::Result<()>| {
        let error = result.unwrap_err();
        assert_eq!(error.kind(), ErrorKind::UnsupportedFeature, "{error:#}");
    };
    let to_memory = |target| link_to_memory(&LinkRequest::new("out", target, object()), &options()).map(|_| ());
    refuse(to_memory(elf(ElfOutput::Relocatable)));
    refuse(to_memory(LinkTarget::Wasm(WasmOptions::default())));
    refuse(link(&LinkRequest::new("out", LinkTarget::Wasm(WasmOptions::default()), object()), &options()));
    let isolated = options().with_isolated_linker("bald");
    refuse(link(&LinkRequest::new("out", elf(ElfOutput::Executable), object()), &isolated));
    assert!(!Path::new("out").exists());
}

/// Two hundred objects with the static C library, enough for several workers, and
/// with sections to collect.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn a_program_with_the_c_library_runs() {
    use std::fmt::Write as _;
    use std::os::unix::fs::PermissionsExt as _;
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let (mut declarations, mut calls) = (String::new(), String::new());
    let mut objects = Vec::new();
    for index in 0..200 {
        write!(declarations, "int part{index}(void);").unwrap();
        write!(calls, "total += part{index}();").unwrap();
        let source = format!("int unused{index}[999] = {{1}}; int part{index}(void) {{ return {index}; }}");
        let Some(object) = compile(directory, X86_64, &format!("part{index}.o"), &source) else { return };
        objects.push(memory(format!("part{index}.o"), &object));
    }
    let main = format!(
        "int printf(const char *, ...); {declarations} int main(void) {{ int total = 0; {calls} printf(\"%d\\n\", total); }}"
    );
    objects.push(memory("main.o", &compile(directory, X86_64, "main.o", &main).unwrap()));
    // Static, as the typed options cannot name a dynamic linker.
    let find = |name: &str| {
        let found = Command::new(compiler()).arg(format!("-print-file-name={name}")).output().unwrap();
        let path = PathBuf::from(String::from_utf8(found.stdout).unwrap().trim());
        std::fs::read(&path).ok().map(|bytes| memory(name, &bytes))
    };
    let library = ["crt1.o", "crti.o", "libc.a", "libgcc.a", "libgcc_eh.a", "crtn.o"].map(find);
    let [Some(crt1), Some(crti), Some(libc), Some(libgcc), Some(libgcc_eh), Some(crtn)] = library else {
        eprintln!("skipping: no static C library to link");
        return;
    };
    let mut inputs = vec![crt1, crti];
    inputs.append(&mut objects);
    inputs.extend([libc, libgcc, libgcc_eh, crtn]);
    let mut elf = ElfOptions::default();
    elf.gc_sections = true;
    let request = LinkRequest::new("program", LinkTarget::Elf(elf), inputs);
    let image = link_to_memory(&request, &LinkOptions::default()).unwrap();
    let program = directory.join("program");
    std::fs::write(&program, &*image).unwrap();
    std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
    let ran = Command::new(program).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "19900\n", "{ran:?}");
}
