//! Driver options, directives and symbol resolution where lld-link differs
//! from link.exe.

use crate::{assert_no_crash, bald_link, coff_tools};
use bald_test_support_pe::coff_object::{COMDAT, TEXT, coff_object, section, section_aux, sym};
use bald_test_support_pe::pe::{
    P, bald_as_lld_link, contains_bytes, file_has_u64, has, header_field, hex, pe_section, read_at_rva, readobj, stderr,
};
use std::process::Command;

const TRIPLE: &str = "x86_64-windows-msvc";

fn console_link(t: &P, entry: &str, out: &str, inputs: &[&std::path::Path], extra: &[&str]) -> std::process::Output {
    let out = format!("/out:{}", t.path(out).display());
    let entry = format!("/entry:{entry}");
    let inputs: Vec<String> = inputs.iter().map(|input| input.display().to_string()).collect();
    let mut args = vec![entry.as_str(), "/subsystem:console", "/nodefaultlib", out.as_str()];
    args.extend(inputs.iter().map(String::as_str));
    args.extend_from_slice(extra);
    bald_link(t, &args)
}

fn assert_ok(output: &std::process::Output, what: &str) {
    assert_no_crash(output, what);
    assert!(output.status.success(), "{what}: {}", stderr(output));
}

/// LLD #190532: `/INCREMENTAL:NO` from `#pragma comment(linker, ...)` is
/// refused as "not allowed in .drectve", while link.exe accepts it.
#[test]
#[ignore = "Bald has this bug (LLD #190532): /INCREMENTAL:NO in .drectve is refused as an unsupported directive"]
fn lld_190532_incremental_no_is_accepted_in_drectve() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    for spelling in ["/INCREMENTAL:NO", "-incremental:no"] {
        let object = t.assemble(
            "pragma",
            TRIPLE,
            &format!(".text\n.globl main\nmain: ret\n.section .drectve,\"yn\"\n.ascii \" {spelling}\"\n"),
        );
        assert_ok(&console_link(&t, "main", "pragma.exe", &[&object], &[]), spelling);
    }
}

/// LLD #193627: with `link main.obj a.lib b.lib`, where a.lib holds fa.dll's
/// import members plus a dllimport caller of `print` and b.lib holds fb.dll's
/// import members plus the object main pulls in (calling `print` directly),
/// link.exe binds `print` to fb.dll but lld-link to fa.dll.
#[test]
#[ignore = "Deliberate choice (LLD #193627): print binds to fa.dll from the earlier library, not fb.dll as link.exe does"]
fn lld_193627_import_from_the_library_of_the_referencing_member() {
    if !coff_tools() || !has("llvm-dlltool") || !has("llvm-lib") {
        eprintln!("skipping: llvm-dlltool or llvm-lib is missing");
        return;
    }
    let t = P::new();
    let mut libs = Vec::new();
    for (dll, member, source) in [
        ("fa", "a", "__declspec(dllimport) void print(void);\nvoid call_a(void) { print(); }\n"),
        ("fb", "b", "void print(void);\nvoid call_a(void);\nvoid call_b(void) { call_a(); print(); }\n"),
    ] {
        let import = t.path(&format!("{dll}.lib"));
        std::fs::write(t.path(&format!("{dll}.def")), format!("LIBRARY {dll}.dll\nEXPORTS\nprint\n")).unwrap();
        bald_test_support_pe::pe::run(
            Command::new("llvm-dlltool")
                .args(["-m", "i386:x86-64", "-d"])
                .arg(t.path(&format!("{dll}.def")))
                .arg("-l")
                .arg(&import),
        );
        let object = t.cc(&format!("{member}.c"), source);
        libs.push(t.llvm_lib(&format!("{member}.lib"), &[&import, &object]));
    }
    let main = t.cc("main.c", "void call_b(void);\nint main(void) { call_b(); return 0; }\n");
    let output = console_link(&t, "main", "main.exe", &[&main, &libs[0], &libs[1]], &[]);
    assert_ok(&output, "main.obj a.lib b.lib");
    let imports = readobj(&["--coff-imports"], &t.path("main.exe"));
    assert!(imports.contains("fb.dll"), "{imports}");
    assert!(!imports.contains("fa.dll"), "{imports}");
}

/// LLD #198126: `/FILEALIGN:1` together with `/MERGE:.text=.data` crashes
/// lld-link; the link should succeed with the code in `.data`.
#[test]
fn lld_198126_filealign_1_with_text_merged_into_data_links() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = t.assemble("repro", TRIPLE, ".text\n.globl startmain\nstartmain:\n  xorl %eax, %eax\n  retq\n");
    let output = bald_link(
        &t,
        &[
            &object.display().to_string(),
            "/subsystem:windows",
            "/machine:x64",
            "/entry:startmain",
            "/nodefaultlib",
            "/filealign:1",
            "/merge:.text=.data",
            &format!("/out:{}", t.path("repro.exe").display()),
        ],
    );
    assert_ok(&output, "/filealign:1 /merge:.text=.data");
    let exe = t.path("repro.exe");
    let entry = hex(&header_field(&exe, "AddressOfEntryPoint"));
    assert_eq!(read_at_rva(&exe, entry, 3), [0x31, 0xc0, 0xc3]);
    let (data, _) = pe_section(&exe, b".data");
    assert!(entry >= data, "entry {entry:#x} is not in .data at {data:#x}");
}

/// LLD #211317: a COMDAT section with selection 0 is refused ("unknown
/// comdat type 0"), while link.exe accepts it (as if it were LARGEST/ANY).
#[test]
#[ignore = "Deliberate choice (LLD #211317): COMDAT selection 0 is refused as unsupported"]
fn lld_211317_comdat_selection_zero_is_accepted() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let body = [0xb8, 0x2a, 0, 0, 0, 0xc3];
    let object = |name: &str| {
        let bytes = coff_object(
            &[section(".text$f", &body, TEXT | COMDAT, &[])],
            &[sym(".text$f", 0, 1, 3).aux(section_aux(body.len() as u32, 1, 0)), sym("vendor_function", 0, 1, 2)],
            0x8664,
        );
        let path = t.path(&format!("{name}.obj"));
        std::fs::write(&path, bytes).unwrap();
        path
    };
    let (first, second) = (object("first"), object("second"));
    let dll = t.path("vendor.dll");
    for inputs in [&[&first][..], &[&first, &second]] {
        let mut args = vec![
            "/dll".to_owned(),
            "/noentry".into(),
            "/machine:x64".into(),
            "/export:vendor_function".into(),
            format!("/out:{}", dll.display()),
        ];
        args.extend(inputs.iter().map(|input| input.display().to_string()));
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        assert_ok(&bald_link(&t, &args), &format!("{} selection-0 objects", inputs.len()));
        let rva = bald_test_support_pe::pe::export_rva(&dll, "vendor_function");
        assert_eq!(read_at_rva(&dll, rva, body.len()), body);
    }
}

/// LLD #220370: with /OPT:REF, a definition reached only through a local
/// import (`__imp_target` resolved to the local `target`) is discarded and
/// its pointer slot holds just the image base; link.exe keeps it.
#[test]
fn lld_220370_opt_ref_keeps_definitions_used_through_local_imports() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let flags = ["-ffunction-sections"];
    let def = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "def.c",
        "__declspec(noinline) int target(void) { return 0x12345678; }\n\
         __declspec(noinline) int keeper(void) { return 1; }\n",
        &flags,
    );
    let user = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "user.c",
        "__declspec(dllimport) int target(void);\nint keeper(void);\nint entry(void) { return target() + keeper(); }\n",
        &flags,
    );
    let output = console_link(&t, "entry", "t.exe", &[&def, &user], &["/opt:ref"]);
    assert_ok(&output, "/opt:ref with a local import");
    let exe = t.path("t.exe");
    let (text, bytes) = pe_section(&exe, b".text");
    let marker = [0xb8, 0x78, 0x56, 0x34, 0x12];
    assert!(contains_bytes(&bytes, &marker), "target() was discarded");
    let offset = bytes.windows(marker.len()).position(|window| window == marker).unwrap() as u64;
    let image_base = hex(&header_field(&exe, "ImageBase"));
    // `target` is exactly `mov $0x12345678, %eax; ret`, so the slot holds the marker's address.
    assert!(file_has_u64(&exe, image_base + text + offset), "no local import slot points at target()");
}

/// LLD #220973: link.exe appends the `_LINK_` environment variable to the
/// command line (`LINK` is prepended), but lld-link prepends both, so a
/// `_LINK_` option does not override the command line.
#[test]
#[ignore = "Bald has this bug (LLD #220973): _LINK_ is prepended to the command line instead of appended"]
fn lld_220973_link_underscore_variable_is_appended() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let object = t.assemble("main", TRIPLE, ".text\n.globl main\nmain: ret\n");
    let output = bald_as_lld_link(t.dir.path())
        .env_remove("LINK")
        .env("_LINK_", "/entry:main")
        .args(["/entry:nothere", "/subsystem:console", "/nodefaultlib"])
        .arg(format!("/out:{}", t.path("main.exe").display()))
        .arg(&object)
        .output()
        .unwrap();
    assert_ok(&output, "_LINK_=/entry:main after /entry:nothere");
}

/// LLD #236426: call graph profile sorting orders sections by symbol name, so
/// several local functions of the same name make the layout change from one
/// link to the next; the output must be deterministic.
#[test]
fn lld_236426_call_graph_profile_sort_is_deterministic_with_shared_local_names() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let mut objects = Vec::new();
    let mut exports = Vec::new();
    for n in 0..24u32 {
        let count = (n * 7919) % 1000 + 1;
        objects.push(t.assemble(
            &format!("o{n}"),
            TRIPLE,
            &format!(
                ".section .text$f{n},\"xr\"\n.globl f{n}\nf{n}:\n  call hot\n  ret\n\
                 .section .text$hot,\"xr\"\nhot:\n  movl ${n}, %eax\n  ret\n\
                 .cg_profile f{n}, hot, {count}\n"
            ),
        ));
        exports.push(format!("/export:f{n}"));
    }
    let mut images = Vec::new();
    // One output name: the export directory records it.
    let dll = t.path("cg.dll");
    for _ in 0..12 {
        let mut args = vec!["/dll".to_owned(), "/noentry".into(), "/machine:x64".into(), "/brepro".into()];
        args.push(format!("/out:{}", dll.display()));
        args.extend(exports.iter().cloned());
        args.extend(objects.iter().map(|object| object.display().to_string()));
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        assert_ok(&bald_link(&t, &args), "call graph profile link");
        images.push(std::fs::read(&dll).unwrap());
    }
    assert!(images.iter().all(|image| *image == images[0]), "layout differs between identical links");
}

/// LLD #247446: a plain `/EXPORT:name` replaces a `/DEF:` forwarder
/// (`name=OLE32.name`) for the same name, in either order; link.exe keeps
/// the forwarder.
#[test]
#[ignore = "Deliberate choice (LLD #247446): /EXPORT:name before /DEF: replaces the .def forwarder with a plain export"]
fn lld_247446_plain_export_keeps_the_def_forwarder() {
    if !coff_tools() {
        return;
    }
    let t = P::new();
    let stub = t.assemble(
        "stub",
        TRIPLE,
        ".text\n.globl CoTaskMemFree\nCoTaskMemFree: ret\n.globl CoTaskMemAlloc\nCoTaskMemAlloc: ret\n",
    );
    let def = t.path("fwd.def");
    std::fs::write(&def, "EXPORTS\n    CoTaskMemAlloc=OLE32.CoTaskMemAlloc\n    CoTaskMemFree=OLE32.CoTaskMemFree\n")
        .unwrap();
    let def = format!("/def:{}", def.display());
    let stub = stub.display().to_string();
    for (name, order) in [
        ("def", &[def.as_str()][..]),
        ("export-def", &["/export:CoTaskMemFree", &def]),
        ("def-export", &[&def, "/export:CoTaskMemFree"]),
    ] {
        let dll = t.path(&format!("{name}.dll"));
        let out = format!("/out:{}", dll.display());
        let mut args = vec!["/dll", "/noentry", "/nodefaultlib", "/machine:x64", &stub, &out];
        args.extend_from_slice(order);
        assert_ok(&bald_link(&t, &args), name);
        let exports = readobj(&["--coff-exports"], &dll);
        assert!(exports.contains("ForwardedTo: OLE32.CoTaskMemFree"), "{name}: {exports}");
        assert!(exports.contains("ForwardedTo: OLE32.CoTaskMemAlloc"), "{name}: {exports}");
    }
}
