//! What an incremental patch must notice: a library that now shadows the one
//! linked, and symbol-table rows of functions the patch moves.

use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, PeCommand, pe_section, run};
use std::path::Path;
use std::process::Command;

/// `/libpath:first` gains a `value.lib` ahead of the one the image was linked
/// with, as something touches the output, or a codegen unit joins the link.
#[test]
fn a_new_library_that_shadows_the_linked_one_is_read() {
    let Some(t) = P::requiring(&["llvm-ar"], "clang, llvm-readobj or llvm-ar missing") else { return };
    let target = "x86_64-pc-windows-msvc";
    let library = |directory: &str, value: u32| {
        std::fs::create_dir_all(t.path(directory)).unwrap();
        let object = t.assemble(directory, target, &format!(".text\n.globl value\nvalue: movl ${value}, %eax\n ret\n"));
        run(Command::new("llvm-ar").arg("rcs").arg(t.path(directory).join("value.lib")).arg(object));
    };
    for churn in [false, true] {
        let _ = std::fs::remove_dir_all(t.path("first"));
        library("first", 0x1111);
        std::fs::remove_file(t.path("first").join("value.lib")).unwrap();
        library("second", 0x2222);
        let unit = |name: &str, body: &str| {
            let object = t.assemble(name, target, &format!(".text\n.globl {name}\n{name}: {body}\n ret\n"));
            let path = t.path(&format!("app.{name}.rcgu.o"));
            std::fs::rename(object, &path).unwrap();
            path
        };
        let start = unit("start", "call value");
        let other = unit("other", "movl $1, %eax");
        let added = unit("added", "movl $3, %eax");
        let (image, cache) = (t.path("shadow.exe"), t.path(&format!("cache-{churn}")));
        let link = |inputs: &[&Path]| {
            run(t
                .as_lld_link()
                .args(["/entry:start", "/subsystem:console", "/nodefaultlib", "/incremental", "/opt:noref"])
                .path_arg("/libpath", &t.path("first"))
                .path_arg("/libpath", &t.path("second"))
                .path_arg("/out", &image)
                .args(inputs)
                .arg("value.lib")
                .env("BALD_CACHE", &cache));
        };
        link(&[&start, &other]);
        unit("other", "movl $2, %eax");
        library("first", 0x1111);
        if churn {
            link(&[&start, &other, &added]);
        } else {
            let touched = std::fs::File::options().write(true).open(&image).unwrap();
            touched.set_modified(std::time::SystemTime::now() + std::time::Duration::from_secs(2)).unwrap();
            link(&[&start, &other]);
        }
        let bytes = std::fs::read(&image).unwrap();
        let holds = |value: u32| bytes.windows(5).any(|code| code[0] == 0xb8 && code[1..] == value.to_le_bytes());
        assert!(holds(0x1111) && !holds(0x2222), "churn {churn}");
    }
}

/// The addresses `name` has in the image's COFF symbol table.
fn listed(image: &Path, name: &str) -> Vec<u64> {
    run(Command::new("llvm-nm").arg(image))
        .lines()
        .filter(|line| line.split(' ').next_back() == Some(name))
        .map(|line| u64::from_str_radix(line.split(' ').next().unwrap(), 16).unwrap())
        .collect()
}

/// A MinGW image keeps its symbol table through patches: a function that
/// moves, within its object or to another, has one row, where its code is.
#[test]
fn patched_symbol_tables_list_moved_functions_once_where_they_are() {
    let Some(t) = P::requiring(&["llvm-nm"], "clang, llvm-readobj or llvm-nm missing") else { return };
    let target = "x86_64-w64-windows-gnu";
    let assemble = |name: &str, body: &str| t.assemble(name, target, &format!(".text\n{body}"));
    let function = |name: &str, linkage: &str, marker: u32, padding: usize| {
        format!("{linkage}\n.p2align 4\n{name}: movl ${marker}, %eax\n{}ret\n", " nop\n".repeat(padding))
    };
    let caller = |name: &str| format!(".globl {name}\n.p2align 4\n{name}: call moved\n ret\n");
    let moved = function("moved", ".globl moved", 0x77, 0);
    let scenarios = [
        // From one edited object to the other.
        (
            "moved",
            0x77,
            [format!("{moved}{}", function("one", ".globl one", 1, 0)), caller("two")],
            [function("one", ".globl one", 1, 0), format!("{moved}{}", caller("two"))],
        ),
        // A static at the start of an object that grows, whose address an
        // earlier object's empty `.text` shares.
        (
            "first",
            0x55,
            [".data\n.globl one\none: .long 1\n".to_owned(), {
                format!("{}.globl two\ntwo: call first\n ret\n", function("first", "", 0x55, 0))
            }],
            [".data\n.globl one\none: .long 1\n".to_owned(), {
                format!("{}.globl two\ntwo: call first\n ret\n", function("first", "", 0x55, 400))
            }],
        ),
    ];
    for (name, marker, before, after) in scenarios {
        let start = assemble("start", ".globl start\nstart: call two\n leaq one(%rip), %rax\n ret\n");
        let last = assemble("last", ".globl last\nlast: ret\n");
        let image = t.path(&format!("{name}.exe"));
        let mut log = String::new();
        for [one, two] in [before, after] {
            let (one, two) = (assemble("one", &one), assemble("two", &two));
            let output = Command::new(bald_as(t.dir.path(), "x86_64-w64-mingw32-ld"))
                .args(["--no-fork", "-e", "start", "--incremental", "--stats", "-o"])
                .arg(&image)
                .args([&start, &one, &two, &last])
                .env("BALD_CACHE", t.path(&format!("cache-{name}")))
                .output()
                .unwrap();
            log = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{log}");
        }
        assert!(log.contains("patch-link:"), "{name}: the edit is patched in place: {log}");
        let addresses = listed(&image, name);
        let [address] = addresses[..] else { panic!("{name}: {addresses:x?}") };
        let code = bald_test_support_pe::pe::read_at_rva(&image, address - 0x1_4000_0000, 5);
        assert_eq!(code, [0xb8, marker, 0, 0, 0], "{name} at {address:#x}");
    }
}

/// GNU strip and objcopy make the exception directory as large as `.pdata`,
/// reserve and all: the table is sorted, and ends in a real function, at that
/// size too, after a full link and after patches that change its last record.
#[test]
fn a_mingw_exception_table_is_sorted_over_its_reserve() {
    let Some(t) = P::with_tools() else { return };
    let object = |name: &str, padding: usize| {
        let source = format!(
            ".text\n.globl {name}\n.p2align 4\n.seh_proc {name}\n{name}: subq $40, %rsp\n.seh_stackalloc 40\n\
             .seh_endprologue\n{} addq $40, %rsp\n ret\n.seh_endproc\n",
            " nop\n".repeat(padding)
        );
        t.assemble(name, "x86_64-w64-windows-gnu", &source)
    };
    let image = t.path("unwind.exe");
    let edits = [[0, 0], [900, 0], [900, 7]];
    for (driver, step) in
        ["x86_64-w64-mingw32-ld", "ld.lld"].iter().flat_map(|driver| (0..3).map(move |step| (driver, step)))
    {
        let [first, last] = edits[step];
        let inputs = [object("start", 0), object("first", first), object("last", last)];
        let output = Command::new(bald_as(t.dir.path(), driver))
            .args(["--no-fork", "-m", "i386pep", "-e", "start", "--incremental", "--stats", "-o"])
            .arg(&image)
            .args(&inputs)
            .env("BALD_CACHE", t.path(&format!("cache-unwind-{driver}")))
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        assert_eq!(log.contains("patch-link:"), step > 0, "{driver} step {step}: {log}");
        let (_, table) = pe_section(&image, b".pdata");
        let begins: Vec<u32> =
            table.chunks(12).filter_map(|r| Some(u32::from_le_bytes(r.get(..12)?[..4].try_into().unwrap()))).collect();
        assert!(begins.len() > 100, "the table has a reserve");
        assert!(begins[0] != 0 && begins.is_sorted(), "{driver} step {step}: {:x?}", &begins[..8]);
    }
}
