use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_drivers::uncached;
mod auto_import;
mod lld_link_driver;
mod lld_link_options;
mod lto;

use bald_test_support_base::elf_core::output_ok;
use bald_test_support_lld::{Flavor, reference_lld};
use bald_test_support_pe::pe::{
    P, PeCommand, assert_runs_42, bald, has, header_field, pdb_stream, readobj, reference_mingw_ld, run, run_err,
    stderr, tools,
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

/// Run a link that must succeed and return its stderr (the `--stats` log).
fn link_log(command: &mut Command) -> String {
    stderr(&output_ok(command, "bald"))
}

/// `llvm-pdbutil <args> <pdb>`, which must succeed.
fn pdbutil(args: &[&str], pdb: &Path) -> String {
    run(Command::new("llvm-pdbutil").args(args).arg(pdb))
}

fn read_u16(bytes: &[u8], at: usize) -> usize {
    u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap()) as usize
}

/// The length-prefixed CodeView records in `bytes[at..end]`.
fn codeview_records(bytes: &[u8], mut at: usize, end: usize) -> impl Iterator<Item = &[u8]> {
    std::iter::from_fn(move || {
        (at < end).then(|| {
            let size = read_u16(bytes, at) + 2;
            let record = &bytes[at..at + size];
            at += size;
            record
        })
    })
}

/// Handwritten MSVC PCH records exercise the actual format on every host:
/// clang-cl's /Yc does not emit LF_PRECOMP/LF_ENDPRECOMP.
#[test]
fn precompiled_codeview_types_match_lld() {
    let Some(t) = P::with_tools() else { return };
    let provider_source = r#"
        .text
        .globl pch_anchor
    pch_anchor:
        ret
        .section .debug$P,"dr"
        .long 4
        .short 10, 0x1001
        .long 0x74
        .short 1
        .byte 0xf2, 0xf1
        .short 6, 0x0014
        .long 42
        .short 10, 0x1002
        .long 0x1000, 0x1000c
    "#;
    let provider = t.cc("pch.s", provider_source);
    let consumer_source = r#"
        .text
        .globl entry
    entry:
        mov $42, %eax
        ret
        .section .debug$T,"dr"
        .long 4
        .short precomp_end-precomp
    precomp:
        .short 0x1509
        .long 0x1000, 1, 42
        .asciz "C:\\old\\pch.obj"
        .p2align 2, 0xf1
    precomp_end:
        .short 10, 0x1002
        .long 0x1000, 0x1000c
        .section .debug$S,"dr"
        .long 4, 0xf1, symbols_end-symbols
    symbols:
        .short udt_end-udt
    udt:
        .short 0x1108
        .long 0x1001
        .asciz "PchPointer"
        .p2align 2, 0
    udt_end:
    symbols_end:
    "#;
    let consumer = t.cc("consumer.s", consumer_source);
    let mut dumps = Vec::new();
    for stem in ["bald", "lld"] {
        let pdb = t.path(&format!("{stem}.pdb"));
        let mut command = if stem == "bald" {
            let mut bald = Command::new(env!("CARGO_BIN_EXE_bald"));
            bald.args(["--no-fork", "/incremental", "--stats"]);
            bald
        } else {
            reference_lld(Flavor::LldLink)
        };
        command
            .args(["/entry:entry", "/nodefaultlib", "/subsystem:console", "/debug:full"])
            .arg(format!("/out:{}", t.path(&format!("{stem}.exe")).display()))
            .path_arg("/pdb", &pdb)
            .arg(&consumer)
            .arg(&provider);
        run(&mut command);
        let text = pdbutil(&["dump", "-types", "-ids", "-symbols", "-globals"], &pdb);
        for expected in ["LF_MODIFIER", "LF_POINTER", "PchPointer", "0x1001"] {
            assert!(text.contains(expected), "missing {expected}: {text}");
        }
        assert!(!text.contains("LF_ENDPRECOMP") && !text.contains("LF_PRECOMP"), "{text}");
        dumps.push(text);
        if stem == "bald" {
            let warm = link_log(&mut command);
            assert!(warm.contains("null-link"), "{warm}");
            // Editing the shared prefix must invalidate every consumer map.
            t.cc("pch.s", &provider_source.replace(".long 0x74", ".long 0x75"));
            assert!(!link_log(&mut command).contains("null-link"));
            let changed_types = pdbutil(&["dump", "-types"], &pdb);
            assert!(changed_types.contains("0x0075"), "{changed_types}");
            t.cc("consumer.s", &consumer_source.replace("0x1000, 1, 42", "0x1000, 2, 42"));
            // As lld-link (LNK4099): a warning, and no types from the consumer.
            let mismatch = link_log(&mut command);
            assert!(mismatch.contains("PCH type count mismatch"), "{mismatch}");
            t.cc("consumer.s", consumer_source);
            t.cc("pch.s", provider_source);
        }
    }
    for kind in ["LF_MODIFIER", "LF_POINTER"] {
        assert_eq!(dumps[0].matches(kind).count(), 1);
        assert_eq!(dumps[0].matches(kind).count(), dumps[1].matches(kind).count());
    }
    let type_dump = |text: &str| text.split("Types (IPI Stream)").next().unwrap().trim().to_owned();
    assert_eq!(type_dump(&dumps[0]), type_dump(&dumps[1]));
}

/// link.exe links objects whose CodeView type graphs contain cycles; lld-link
/// rejects them. Each record of the cycle keeps an index of its own.
#[test]
fn cyclic_codeview_types_link() {
    let Some(t) = P::with_tools() else { return };
    let source = r#"
        .text
        .globl entry
    entry:
        mov $42, %eax
        ret
        .section .debug$T,"dr"
        .long 4
        .short 10, 0x1002
        .long 0x1001, 0x1000c
        .short 10, 0x1002
        .long 0x1000, 0x1000c
        .section .debug$S,"dr"
        .long 4, 0xf1, symbols_end-symbols
    symbols:
        .short udt_end-udt
    udt:
        .short 0x1108
        .long 0x1000
        .asciz "CyclicPointer"
        .p2align 2, 0
    udt_end:
    symbols_end:
    "#;
    let object = t.cc("cyclic.s", source);
    let pdb = t.path("cyclic.pdb");
    let mut command = Command::new(env!("CARGO_BIN_EXE_bald"));
    command
        .args(["--no-fork", "/incremental", "--stats"])
        .args(["/entry:entry", "/nodefaultlib", "/subsystem:console", "/debug:full"])
        .path_arg("/out", &t.path("cyclic.exe"))
        .path_arg("/pdb", &pdb)
        .arg(&object);
    run(&mut command);
    let check = || {
        let text = pdbutil(&["dump", "-types", "-globals"], &pdb);
        assert_eq!(text.matches("LF_POINTER").count(), 2, "{text}");
        assert!(text.contains("referent = 0x1001") && text.contains("referent = 0x1000"), "{text}");
        assert!(text.contains("CyclicPointer"), "{text}");
    };
    check();
    t.cc("cyclic.s", &source.replace("$42, %eax", "$41, %eax\n        inc %eax"));
    link_log(&mut command);
    check();
}

/// The native compiler complements the portable record fixture with real PCHs.
#[cfg(windows)]
#[test]
fn msvc_precompiled_types_survive_archive_relocation() {
    use bald_test_support_drivers::command_in;

    let t = P::new();
    fs::write(t.path("pch.h"), "struct PchValue { int number; };\n").unwrap();
    fs::write(t.path("pch.cpp"), "#include \"pch.h\"\nextern \"C\" int helper(PchValue* p){return p->number+1;}\n")
        .unwrap();
    fs::write(t.path("consumer.cpp"), "#include \"pch.h\"\nextern \"C\" int helper(PchValue*);\nextern \"C\" int entry(){PchValue local={41};return helper(&local);}\n").unwrap();
    for (stem, mode) in [("pch", "/Ycpch.h"), ("consumer", "/Yupch.h")] {
        run(command_in("cl.exe", t.dir.path())
            .args(["/nologo", "/c", "/Z7", "/Od", "/GS-", "/GR-", "/Fppch.pch", mode])
            .arg(format!("/Fo{stem}.obj"))
            .arg(format!("{stem}.cpp")));
    }
    let records = readobj(&["--codeview"], &t.path("consumer.obj"));
    assert!(records.contains("LF_PRECOMP"), "{records}");
    let archive = t.llvm_lib("relocated.lib", &[&t.path("pch.obj")]);
    fs::remove_file(t.path("pch.obj")).unwrap();
    fs::remove_file(t.path("pch.pch")).unwrap();
    let image = t.path("pch.exe");
    let pdb = t.path("pch.pdb");
    run(Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:full"])
        .path_arg("/out", &image)
        .path_arg("/pdb", &pdb)
        .arg(t.path("consumer.obj"))
        .arg(archive));
    assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
    let text = pdbutil(&["dump", "-types", "-symbols"], &pdb);
    for name in ["PchValue", "helper", "local"] {
        assert!(text.contains(name), "missing {name}: {text}");
    }
    assert!(!text.contains("<unknown UDT>"), "{text}");
}

/// MSVC /Zi objects use independently numbered TPI/IPI streams in a shared
/// compiler PDB. Relocation beside an archive must work after its build path
/// disappears, including objects compiled at earlier ages of that same PDB.
#[cfg(windows)]
#[test]
fn msvc_type_server_pdb_survives_archive_relocation() {
    bald_test_support_host_tools::skip_unless!(has("cl.exe"), "skipping: MSVC compiler unavailable");
    let t = P::new();
    fs::write(t.path("shared.h"), "struct ServerValue { int number; };\nextern int helper(ServerValue*);\n").unwrap();
    let first = "#include \"shared.h\"\nextern \"C\" int entry(){ServerValue local={41};return helper(&local);}\n";
    let second = "#include \"shared.h\"\n__declspec(noinline) int helper(ServerValue* value){volatile int increment=1;return value->number+increment;}\n";
    let compiler_pdb = t.path("compiler.pdb");
    let mut objects = Vec::new();
    for (name, source) in [("first", first), ("second", second)] {
        let cpp = t.path(&format!("{name}.cpp"));
        let obj = t.path(&format!("{name}.obj"));
        fs::write(&cpp, source).unwrap();
        run(Command::new("cl.exe")
            .args(["/nologo", "/c", "/Zi", "/Od", "/GS-", "/GR-"])
            .arg(format!("/Fd{}", compiler_pdb.display()))
            .arg(format!("/Fo{}", obj.display()))
            .arg(cpp));
        objects.push(obj);
    }
    let relocated = t.path("relocated");
    fs::create_dir(&relocated).unwrap();
    fs::rename(&compiler_pdb, relocated.join("compiler.pdb")).unwrap();
    let archive = relocated.join("input.lib");
    run(Command::new("llvm-lib").path_arg("/out", &archive).args(&objects));
    let image = t.path("typeserver.exe");
    let pdb = t.path("typeserver.pdb");
    let mut linker = Command::new(env!("CARGO_BIN_EXE_bald"));
    linker
        .args([
            "/incremental",
            "--stats",
            "--no-fork",
            "/machine:x64",
            "/entry:entry",
            "/subsystem:console",
            "/nodefaultlib",
            "/debug:full",
        ])
        .path_arg("/out", &image)
        .path_arg("/pdb", &pdb)
        .arg(&archive);
    run(&mut linker);
    assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
    let text = pdbutil(&["dump", "-types", "-ids", "-symbols", "-l"], &pdb);
    for expected in ["ServerValue", "helper", "increment", "first.cpp", "second.cpp"] {
        assert!(text.contains(expected), "missing {expected}: {text}");
    }
    assert!(!text.contains("<unknown UDT>"), "{text}");
    let warm = link_log(&mut linker);
    assert!(warm.contains("null-link"), "{warm}");
    // The compiler PDB is a link dependency: corrupting it forces a full link,
    // which drops those objects' debug information with LNK4099 as lld-link
    // does (see unusable_type_server_pdbs_drop_only_that_objects_debug_info).
    use std::io::Write;
    fs::OpenOptions::new().append(true).open(relocated.join("compiler.pdb")).unwrap().write_all(&[1]).unwrap();
    let corrupted = link_log(&mut linker);
    assert!(!corrupted.contains("null-link") && corrupted.contains("LNK4099"), "{corrupted}");
}

/// Recompiling a /Zi object appends its new types to the compiler PDB its
/// project shares. A re-placing patch merges what was appended, and the
/// patched object's symbols name those types; a compiler PDB written anew
/// (another GUID) links in full.
#[cfg(windows)]
#[test]
fn msvc_type_server_edits_patch() {
    bald_test_support_host_tools::skip_unless!(has("cl.exe"), "skipping: MSVC compiler unavailable");
    let t = P::new();
    fs::write(t.path("shared.h"), "struct ServerValue { int number; };\nextern int helper(ServerValue*);\n").unwrap();
    let compiler_pdb = t.path("compiler.pdb");
    let compile = |name: &str, source: String| {
        let cpp = t.path(&format!("{name}.cpp"));
        fs::write(&cpp, source).unwrap();
        run(Command::new("cl.exe")
            .args(["/nologo", "/c", "/Zi", "/Od", "/GS-", "/GR-"])
            .arg(format!("/Fd{}", compiler_pdb.display()))
            .arg(format!("/Fo{}", t.path(&format!("{name}.obj")).display()))
            .arg(cpp));
    };
    let first = || "#include \"shared.h\"\nextern \"C\" int entry(){ServerValue local={41};return helper(&local);}\n";
    // Each version adds a type, which the compiler appends to its PDB.
    let second = |n: u32| {
        format!(
            "#include \"shared.h\"\nstruct Extra{n} {{ int a; short b; }};\n__declspec(noinline) int \
             helper(ServerValue* value){{volatile Extra{n} e{{{n},1}};volatile int increment=e.a;\
             return value->number+increment;}}\n"
        )
    };
    compile("first", first().into());
    compile("second", second(1));
    let image = t.path("app.exe");
    let pdb = t.path("app.pdb");
    let mut linker = Command::new(env!("CARGO_BIN_EXE_bald"));
    linker
        .args(["/incremental", "--stats", "--no-fork", "/machine:x64", "/entry:entry", "/subsystem:console"])
        .args(["/nodefaultlib", "/debug:full"])
        .path_arg("/out", &image)
        .path_arg("/pdb", &pdb)
        .args([t.path("first.obj"), t.path("second.obj")]);
    link_log(&mut linker);
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
    let check = |n: u32| {
        assert_eq!(Command::new(&image).status().unwrap().code(), Some(41 + n as i32));
        pdbutil(&["dump", "-all"], &pdb);
        let symbols = pdbutil(&["dump", "-symbols", "-types"], &pdb);
        assert!(symbols.contains(&format!("(Extra{n}), register")), "{n}: {symbols}");
        assert!(!symbols.contains("<unknown UDT>"), "{symbols}");
    };
    for n in 2..=3 {
        compile("second", second(n));
        let log = link_log(&mut linker);
        assert!(log.contains("patch-link"), "{n}: {log}");
        check(n);
    }
    // A body edit adds no types: the patch leaves the TPI unread.
    compile("second", second(3).replace("increment=e.a;", "increment=e.a+1;"));
    let log = link_log(&mut linker);
    assert!(log.contains("patch-link") && !log.contains("pe-patch-tpi-gather"), "{log}");
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(45));
    pdbutil(&["dump", "-all"], &pdb);
    assert!(pdbutil(&["dump", "-symbols"], &pdb).contains("(Extra3), register"));
    fs::remove_file(&compiler_pdb).unwrap();
    compile("first", first().into());
    compile("second", second(4));
    let log = link_log(&mut linker);
    assert!(!log.contains("patch-link"), "{log}");
    check(4);
}

/// Without a cache, a link records a /Zi object's compiler PDB by path rather
/// than reading it, and `/reproduce` still ships it.
#[cfg(windows)]
#[test]
fn uncached_links_still_reproduce_compiler_pdbs() {
    bald_test_support_host_tools::skip_unless!(has("cl.exe"), "skipping: MSVC compiler unavailable");
    let t = P::new();
    let cpp = t.path("entry.cpp");
    let obj = t.path("entry.obj");
    fs::write(
        &cpp,
        "struct ReproValue { int number; };\nextern \"C\" int entry(){ReproValue v={42};return v.number;}\n",
    )
    .unwrap();
    run(Command::new("cl.exe")
        .args(["/nologo", "/c", "/Zi", "/Od", "/GS-", "/GR-"])
        .arg(format!("/Fd{}", t.path("compiler.pdb").display()))
        .arg(format!("/Fo{}", obj.display()))
        .arg(cpp));
    let image = t.path("repro.exe");
    let tar = t.path("repro.tar");
    run(uncached(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "/machine:x64", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:full"])
        .path_arg("/out", &image)
        .path_arg("/pdb", &t.path("repro.pdb"))
        .path_arg("/reproduce", &tar)
        .arg(&obj));
    assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
    // The object names the PDB too: look only at the archive's entry names.
    let archive = fs::read(&tar).unwrap();
    let mut entries = Vec::new();
    let mut at = 0;
    while at + 512 <= archive.len() && archive[at] != 0 {
        let field = |range: std::ops::Range<usize>| {
            let bytes = &archive[at + range.start..at + range.end];
            String::from_utf8_lossy(&bytes[..bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len())]).into_owned()
        };
        entries.push(format!("{}/{}", field(345..500), field(0..100)));
        let size = usize::from_str_radix(field(124..136).trim(), 8).unwrap();
        at += 512 + size.div_ceil(512) * 512;
    }
    assert!(entries.iter().any(|name| name.ends_with("compiler.pdb")), "compiler PDB not reproduced: {entries:?}");
    assert!(pdbutil(&["dump", "-types"], &t.path("repro.pdb")).contains("ReproValue"));
}

/// `server.pdb` with a struct `ServerValue`, its bytes, and an object whose
/// types are in it.
fn type_server(t: &P) -> (Vec<u8>, PathBuf) {
    // A PDB to serve types: a struct `ServerValue`.
    let server_object = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "server.c",
        "struct ServerValue { int number; double weight; };\n\
         struct ServerValue served;\nint server_entry(void) { return 0; }\n",
        &["-g", "-gcodeview"],
    );
    let link_server = |pdb: &str| {
        run(Command::new(env!("CARGO_BIN_EXE_bald"))
            .args(["--no-fork", "/entry:server_entry", "/subsystem:console"])
            .args(["/nodefaultlib", "/debug"])
            .arg(format!("/out:{}", t.path(&format!("{pdb}.exe")).display()))
            .arg(format!("/pdb:{}", t.path(&format!("{pdb}.pdb")).display()))
            .arg(&server_object));
    };
    link_server("server");
    let server = fs::read(t.path("server.pdb")).unwrap();
    let guid = &pdb_stream(&server, 1)[12..28].to_vec();
    let types = pdbutil(&["dump", "-types"], &t.path("server.pdb"));
    let index = types
        .lines()
        .find(|line| line.contains("LF_STRUCTURE") && line.contains("`ServerValue`"))
        .and_then(|line| line.trim().split(' ').next())
        .unwrap();
    // The full definition follows its forward reference.
    let index = u32::from_str_radix(&index[2..], 16).unwrap() + 2;
    let guid: Vec<String> = guid.iter().map(|b| format!("0x{b:02x}")).collect();
    let user = t.cc(
        "user.s",
        &format!(
            ".text\n.globl entry\nentry:\nmovl $42, %eax\nret\n\
             .section .debug$T,\"dr\"\n.long 4\n.short ts_end-ts\nts:\n.short 0x1515\n\
             .byte {}\n.long 1\n.asciz \"server.pdb\"\n.p2align 2, 0xf1\nts_end:\n\
             .section .debug$S,\"dr\"\n.long 4, 0xf1, syms_end-syms\nsyms:\n\
             .short udt_end-udt\nudt:\n.short 0x1108\n.long {index:#x}\n\
             .asciz \"ServerAlias\"\n.p2align 2, 0\nudt_end:\nsyms_end:\n",
            guid.join(",")
        ),
    );
    (server, user)
}

/// An object naming a compiler PDB (LF_TYPESERVER2) takes its types from it.
/// When that PDB is missing or of another build, the object links without
/// its debug information and a warning, as lld-link and link.exe (LNK4099)
/// link it: prebuilt libraries routinely come without their `vc140.pdb`.
#[test]
fn unusable_type_server_pdbs_drop_only_that_objects_debug_info() {
    let Some(t) = P::with_tools() else { return };
    let (server, user) = type_server(&t);
    let link = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_bald"));
        command
            .args(["--no-fork", "/entry:entry", "/subsystem:console"])
            .args(["/nodefaultlib", "/debug"])
            .path_arg("/out", &t.path("user.exe"))
            .path_arg("/pdb", &t.path("user.pdb"))
            .arg(&user);
        link_log(&mut command)
    };
    let symbols = || pdbutil(&["dump", "-types", "-globals", "-publics"], &t.path("user.pdb"));
    assert!(!link().contains("LNK4099"));
    let text = symbols();
    assert!(text.contains("`ServerAlias`") && text.contains("number"), "{text}");
    // `/reproduce` ships the compiler PDB it read, as lld-link does, also
    // without a relink cache (which records it otherwise).
    let tar = t.path("repro.tar");
    run(uncached(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug"])
        .path_arg("/out", &t.path("repro.exe"))
        .path_arg("/pdb", &t.path("repro.pdb"))
        .path_arg("/reproduce", &tar)
        .arg(&user));
    if has("tar") {
        let members = run(Command::new("tar").arg("-tf").arg(&tar));
        assert!(members.lines().any(|member| member.ends_with("server.pdb")), "{members}");
    }
    // Of another build: another GUID.
    let guid = pdb_stream(&server, 1)[12..28].to_vec();
    let at = server.windows(16).position(|w| w == guid).unwrap();
    let mut other = server.clone();
    other[at] ^= 1;
    fs::write(t.path("server.pdb"), other).unwrap();
    for missing in [false, true] {
        if missing {
            fs::remove_file(t.path("server.pdb")).unwrap();
        }
        let warnings = link();
        assert!(warnings.contains("cannot use debug info for"), "{warnings}");
        assert!(warnings.contains("LNK4099"), "{warnings}");
        let text = symbols();
        assert!(!text.contains("ServerAlias"), "{text}");
        assert!(text.contains("`entry`"), "{text}");
    }
}

/// CMake's COMPILE_PDB_NAME can give the compiler's PDB the name of the
/// target's, as c-ares does. As with link.exe, the link's PDB takes its place
/// and goes on serving the same types, for the next link too.
#[test]
fn pdb_can_replace_the_compiler_pdb_of_its_objects() {
    let Some(t) = P::with_tools() else { return };
    let (server, user) = type_server(&t);
    let image = t.path("user.exe");
    let pdb = t.path("server.pdb");
    let link = |flag: &str| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_bald"));
        command.args(["--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug", flag]);
        let log = link_log(command.path_arg("/out", &image).path_arg("/pdb", &pdb).arg(&user));
        assert!(!log.contains("LNK4099"), "{log}");
        let text = pdbutil(&["dump", "-types", "-globals"], &pdb);
        assert!(text.contains("`ServerAlias`") && text.contains("number"), "{text}");
        // The image and the PDB agree on a GUID and an age.
        let image = fs::read(&image).unwrap();
        let at = image.windows(4).position(|w| w == b"RSDS").unwrap() + 4;
        let pdb = fs::read(&pdb).unwrap();
        let (info, dbi) = (pdb_stream(&pdb, 1), pdb_stream(&pdb, 3));
        assert_eq!(image[at..at + 16], info[12..28]);
        assert_eq!(image[at + 16..at + 20], dbi[8..12]);
        (info[12..28].to_vec(), info[8])
    };
    let guid = pdb_stream(&server, 1)[12..28].to_vec();
    for flag in ["/incremental", "/incremental:no"] {
        fs::write(&pdb, &server).unwrap();
        for _ in 0..2 {
            let (kept, age) = link(flag);
            assert!(kept == guid && age > 1, "{flag}: {kept:x?} {age}");
        }
        // A compiler wrote its PDB anew.
        fs::write(&pdb, &server).unwrap();
        assert_eq!(link(flag), (guid.clone(), 2), "{flag}");
    }
    // A hash of the image knows the GUID before the types are merged: as
    // with lld-link, the PDB is another one then.
    fs::write(&pdb, &server).unwrap();
    assert_ne!(link("/Brepro").0, guid);
}

/// As above, with MSVC, which goes on adding to the linker's PDB.
#[cfg(windows)]
#[test]
fn msvc_recompiles_into_the_pdb_of_the_link() {
    bald_test_support_host_tools::skip_unless!(has("cl.exe"), "skipping: MSVC compiler unavailable");
    let t = P::new();
    let pdb = t.path("same.pdb");
    let compile = |name: &str, source: &str| {
        let (c, obj) = (t.path(&format!("{name}.c")), t.path(&format!("{name}.obj")));
        fs::write(&c, source).unwrap();
        run(Command::new("cl.exe")
            .args(["/nologo", "/c", "/Zi", "/GS-"])
            .arg(format!("/Fd{}", pdb.display()))
            .arg(format!("/Fo{}", obj.display()))
            .arg(c));
        obj
    };
    let first = "struct First { int one; };\nint helper(struct First *);\n\
                 int entry(void) { struct First f = {42}; return helper(&f); }\n";
    let second = "struct First { int one; };\nunion Second { int two; };\n\
                  int helper(struct First *f) { union Second s; s.two = f->one; return s.two; }\n";
    let objects = [compile("first", first), compile("second", second)];
    let image = t.path("same.exe");
    for flag in ["/incremental", "/incremental:no"] {
        for step in 0..3 {
            if step == 2 {
                compile(
                    "first",
                    &format!("struct Third {{ long {}; }} third;\n{first}", flag.replace([':', '/'], "_")),
                );
            }
            let mut linker = Command::new(env!("CARGO_BIN_EXE_bald"));
            linker.args(["--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:full", flag]);
            let log = link_log(linker.path_arg("/out", &image).path_arg("/pdb", &pdb).args(&objects));
            assert!(!log.contains("LNK4099"), "{flag} {step}: {log}");
            assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
            let text = pdbutil(&["dump", "-types", "-symbols", "-l"], &pdb);
            for expected in ["First", "Second", "helper", "first.c", "second.c"] {
                assert!(text.contains(expected), "{flag} {step}: missing {expected}: {text}");
            }
            assert!(step < 2 || text.contains("Third"), "{flag}: {text}");
        }
    }
}

/// PE links must populate the shared profiler, including when --stats is off.
#[test]
fn pe_time_trace_contains_link_phases() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc("trace.c", "int entry(void){return 0;}\n");
    let trace = t.path("trace.json");
    run(bald("entry", &t.path("trace.exe"))
        .arg("--time-trace-granularity=0")
        .arg(format!("--time-trace={}", trace.display()))
        .arg(object));
    let text = fs::read_to_string(trace).unwrap();
    let mut previous = 0;
    for phase in ["pe-init", "pe-inputs", "pe-load", "pe-parse", "pe-link", "pe-write", "pe-cleanup"] {
        let position = text.find(&format!("\"name\":\"{phase}\"")).expect(&text);
        assert!(position > previous, "out-of-order phase {phase}: {text}");
        previous = position;
    }
}

/// `--subsystem windows` selects the GUI subsystem; the default is console.
#[test]
fn subsystem_selection() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("s.c", "int entry(void){ return 0; }\n");
    let con = t.link_bald("con.exe", "entry", &[&o]);
    assert!(header_field(&con, "Subsystem").contains("CUI"), "default should be console");

    let gui = t.path("gui.exe");
    run(bald("entry", &gui).args(["--subsystem", "windows"]).args(["-m", "i386pep"]).arg(&o));
    assert!(header_field(&gui, "Subsystem").contains("GUI"), "--subsystem windows should be GUI");

    // GNU ld's names and numbers (C syntax), with the version parts given;
    // `windows:6` keeps the default minor version. ld reads the version
    // with strtoul: `console:` is major 0, a minor follows only a `.`.
    for (value, subsystem, version) in [
        ("wince", "IMAGE_SUBSYSTEM_WINDOWS_CE_GUI (0x9)", ("5", "2")),
        ("9", "IMAGE_SUBSYSTEM_WINDOWS_CE_GUI (0x9)", ("5", "2")),
        ("0x10", "0x10", ("5", "2")),
        ("07:4.1", "IMAGE_SUBSYSTEM_POSIX_CUI (0x7)", ("4", "1")),
        ("xbox", "IMAGE_SUBSYSTEM_XBOX (0xE)", ("5", "2")),
        ("native", "IMAGE_SUBSYSTEM_NATIVE (0x1)", ("5", "2")),
        ("windows:6", "IMAGE_SUBSYSTEM_WINDOWS_GUI (0x2)", ("6", "2")),
        ("10", "IMAGE_SUBSYSTEM_EFI_APPLICATION (0xA)", ("5", "2")),
        ("console:", "IMAGE_SUBSYSTEM_WINDOWS_CUI (0x3)", ("0", "2")),
        ("console:0x10.010", "IMAGE_SUBSYSTEM_WINDOWS_CUI (0x3)", ("16", "8")),
        ("console:.5", "IMAGE_SUBSYSTEM_WINDOWS_CUI (0x3)", ("0", "5")),
    ] {
        let exe = t.path("sub.exe");
        run(bald("entry", &exe).args(["--subsystem", value]).args(["-m", "i386pep"]).arg(&o));
        assert_eq!(header_field(&exe, "Subsystem"), subsystem, "{value}");
        let actual = (header_field(&exe, "MajorSubsystemVersion"), header_field(&exe, "MinorSubsystemVersion"));
        assert_eq!((actual.0.as_str(), actual.1.as_str()), version, "{value}");
    }
    // A version with more after it is GNU ld's warning, not an error.
    for (value, version) in [("windows:6.1.2", ("6", "1")), ("console:6.x", ("6", "0"))] {
        let exe = t.path("warn.exe");
        let output =
            output_ok(bald("entry", &exe).args(["--subsystem", value]).args(["-m", "i386pep"]).arg(&o), "bald");
        assert!(
            stderr(&output).contains("warning: bad version number in -subsystem option"),
            "{value}: {}",
            stderr(&output)
        );
        let actual = (header_field(&exe, "MajorSubsystemVersion"), header_field(&exe, "MinorSubsystemVersion"));
        assert_eq!((actual.0.as_str(), actual.1.as_str()), version, "{value}");
    }
    // lld-link's names are not GNU ld's.
    for value in ["bogus", "70000", "gui", "efi_application", "Console"] {
        let error =
            run_err(bald("entry", &t.path("bad.exe")).args(["--subsystem", value]).args(["-m", "i386pep"]).arg(&o));
        assert!(error.contains(&format!("invalid subsystem type {value}")), "{error}");
    }
    // Without -e, `native` and `posix` take GNU ld's startup names. As in
    // GNU ld, an executable without its entry symbol starts at `.text`,
    // with a warning only when `-e` named it.
    let gnu = |flags: &[&str], object: &Path| {
        output_ok(
            Command::new(bald_test_support_base::bald_executable())
                .args(["--no-fork", "-m", "i386pep", "-o"])
                .arg(t.path("n.exe"))
                .args(flags)
                .arg(object),
            "bald",
        )
    };
    for (value, startup) in [("native", "NtProcessStartup"), ("posix", "__PosixProcessStartup")] {
        let n = t.cc("n.c", &format!("int {startup}(void) {{ return 0; }}\n"));
        gnu(&["--subsystem", value], &n);
        let output = gnu(&["--subsystem", value], &o);
        assert!(!stderr(&output).contains("warning"), "{}", stderr(&output));
        assert_eq!(header_field(&t.path("n.exe"), "AddressOfEntryPoint"), "0x1000");
    }
    let output = gnu(&["-e", "nosuch"], &o);
    assert!(
        stderr(&output).contains("warning: cannot find entry symbol nosuch; defaulting to 0000000140001000"),
        "{}",
        stderr(&output)
    );
}

/// GNU PE controls must populate the optional header and drive layout, not be
/// accepted as compatibility no-ops.
#[test]
fn optional_header_controls_reach_pe_image() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("hdr.c", "int entry(void){ return 0; }\n");
    let exe = t.path("hdr.exe");
    run(bald("entry", &exe)
        .args([
            "--subsystem=windows:7.5",
            "--stack=0x300000,0x8000",
            "--heap=0x400000,0x9000",
            "--file-alignment=1024",
            "--section-alignment=8192",
            "--major-os-version=10",
            "--minor-os-version=2",
            "--major-image-version=3",
            "--minor-image-version=4",
        ])
        .args(["-m", "i386pep"])
        .arg(&o));
    for (field, expected) in [
        ("SectionAlignment", "8192"),
        ("FileAlignment", "1024"),
        ("MajorOperatingSystemVersion", "10"),
        ("MinorOperatingSystemVersion", "2"),
        ("MajorImageVersion", "3"),
        ("MinorImageVersion", "4"),
        ("MajorSubsystemVersion", "7"),
        ("MinorSubsystemVersion", "5"),
        ("SizeOfStackReserve", "3145728"),
        ("SizeOfStackCommit", "32768"),
        ("SizeOfHeapReserve", "4194304"),
        ("SizeOfHeapCommit", "36864"),
    ] {
        assert_eq!(header_field(&exe, field), expected, "wrong {field}");
    }
    assert!(header_field(&exe, "Subsystem").contains("GUI"));
}

/// GNU ld 2.44 warns "cannot create PDB file" and still writes the image
/// when `--pdb` names a file it cannot create; ld.lld fails the link.
#[test]
fn an_uncreatable_gnu_pdb_is_a_warning() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc_flags("x86_64-pc-windows-msvc", "nopdb.c", "int entry(void){return 0;}\n", &["-g"]);
    let exe = t.path("nopdb.exe");
    let output = bald("entry", &exe).arg("--pdb").arg(t.path("missing-dir/nopdb.pdb")).arg(&o).output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(stderr.contains("warning: cannot create PDB file"), "{stderr}");
    assert!(exe.exists());
}

#[test]
fn pdb_and_codeview_identity_match() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "debug.c",
        "int helper(int x){return x+1;} int entry(void){return helper(8);}\n",
        &["-g"],
    );
    let exe = t.path("debug.exe");
    let pdb = t.path("debug.pdb");
    run(bald("entry", &exe).arg("--pdb").arg(&pdb).arg(&o));

    let debug = readobj(&["--coff-debug-directory"], &exe);
    assert!(debug.contains("Type: CodeView"), "{debug}");
    assert!(debug.contains("PDBFileName: debug.pdb"), "{debug}");

    // Compare raw GUID bytes so textual GUID endianness cannot hide a mismatch.
    let image = fs::read(&exe).unwrap();
    let rsds = image.windows(4).position(|w| w == b"RSDS").unwrap();
    let pdb_bytes = fs::read(&pdb).unwrap();
    let info = pdb_stream(&pdb_bytes, 1);
    assert_eq!(&image[rsds + 4..rsds + 20], &info[12..28]);
    assert!(pdb_bytes.starts_with(b"Microsoft C/C++ MSF 7.00"));
    // The DBI build number is in the new version format, 14.11, as
    // lld-link and MSVC's linker write it.
    let dbi = pdb_stream(&pdb_bytes, 3);
    assert_eq!(u16::from_le_bytes([dbi[14], dbi[15]]), 0x8e0b);

    if has("llvm-pdbutil") {
        let summary = pdbutil(&["dump", "-summary", "-modules", "-files", "-symbols", "-publics", "-l"], &pdb);
        assert!(summary.contains("Age: 1") && summary.contains("Has Debug Info: true"));
        assert!(summary.contains("debug.c"), "{summary}");
        assert!(summary.contains("S_PUB32") && summary.contains("helper"), "{summary}");
        assert!(summary.contains("line/addr entries"), "{summary}");
    }
}

#[test]
fn mingw_export_side_outputs_are_reusable() {
    let Some(t) = P::with_tools() else { return };
    let dll_obj = t.cc("provider.c", "int exported_data=40; int exported_func(int x){return x+2;}\n");
    let dll = t.path("provider.dll");
    let implib = t.path("provider.lib");
    let def = t.path("provider.def");
    run(Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "--dll", "--export-all-symbols", "--out-implib"])
        .arg(&implib)
        .arg("--output-def")
        .arg(&def)
        .arg("-o")
        .arg(&dll)
        .arg(&dll_obj));

    let exports = readobj(&["--coff-exports"], &dll);
    assert!(exports.contains("exported_func") && exports.contains("exported_data"), "{exports}");
    let definition = fs::read_to_string(&def).unwrap();
    assert!(definition.contains("exported_func"), "{definition}");
    assert!(definition.lines().any(|line| line.contains("exported_data") && line.contains("DATA")));

    // Consume the generated archive in another bald link. This covers both
    // its linker index (__imp_ names) and its short-import records.
    let Some(kernel32) = t.import_lib("kernel32", &["ExitProcess"]) else {
        eprintln!("skipping: llvm-dlltool unavailable");
        return;
    };
    let client = t.cc(
        "client.c",
        "__declspec(dllimport) int exported_func(int);\n\
         __declspec(dllimport) extern int exported_data;\n\
         __declspec(dllimport) __declspec(noreturn) void ExitProcess(unsigned);\n\
         void mainCRTStartup(void){ExitProcess(exported_func(exported_data));}\n",
    );
    let inputs: [&Path; 3] = [&client, &implib, &kernel32];
    let exe = t.link_bald("client.exe", "mainCRTStartup", &inputs);
    let imports = readobj(&["--coff-imports"], &exe);
    assert!(
        imports.contains("provider.dll") && imports.contains("exported_func") && imports.contains("exported_data"),
        "{imports}"
    );
    let lld_exe = t.link_lld("client-lld.exe", "mainCRTStartup", &inputs);
    assert!(readobj(&["--coff-imports"], &lld_exe).contains("provider.dll"));
    assert_runs_42(&exe);
}

#[test]
fn pe_large_address_aware_can_be_disabled() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc("laa.c", "int entry(void){return 0;}\n");
    let normal = t.path("normal.exe");
    run(bald("entry", &normal).arg(&object));
    let laa = |path: &Path| readobj(&["--file-headers"], path).contains("IMAGE_FILE_LARGE_ADDRESS_AWARE");
    assert!(laa(&normal));
    // GNU's x86-64 emulation has no large-address-aware toggle.
    for option in ["--large-address-aware", "--disable-large-address-aware"] {
        let error = run_err(bald("entry", &t.path("rejected.exe")).args(["-m", "i386pep"]).arg(option).arg(&object));
        assert!(error.contains("unrecognized option"), "{error}");
    }
    let i386 = t.cc_target("i686-pc-windows-msvc", "laa32.c", "int entry(void){return 0;}\n");
    for enabled in [true, false] {
        let image = t.path("i386.exe");
        run(bald("_entry", &image)
            .arg(if enabled { "--large-address-aware" } else { "--disable-large-address-aware" })
            .args(["-m", "i386pe"])
            .arg(&i386));
        assert_eq!(laa(&image), enabled);
        // MSVC exposes the 64-bit toggle as /LARGEADDRESSAWARE[:NO].
        let option = if enabled { "/largeaddressaware" } else { "/largeaddressaware:no" };
        for reference in [false, true] {
            let image = t.path(if reference { "reference.exe" } else { "lld.exe" });
            let mut command = if reference { reference_lld(Flavor::LldLink) } else { t.as_lld_link() };
            run(command
                .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", option])
                .path_arg("/out", &image)
                .arg(&object));
            assert_eq!(laa(&image), enabled);
        }
    }
}

/// GNU ld's i386pe takes `--enable-extra-pe-debug` and i386pep only
/// `--enable-extra-pep-debug`; each rejects the other's spelling.
#[test]
fn pe_extra_debug_spelling_follows_the_emulation() {
    let Some(t) = P::with_tools() else { return };
    let x64 = t.cc("dbg64.c", "int entry(void){return 0;}\n");
    let i386 = t.cc_target("i686-pc-windows-msvc", "dbg32.c", "int entry(void){return 0;}\n");
    for (emulation, entry, object, accepted, rejected) in [
        ("i386pep", "entry", &x64, "--enable-extra-pep-debug", "--enable-extra-pe-debug"),
        ("i386pe", "_entry", &i386, "--enable-extra-pe-debug", "--enable-extra-pep-debug"),
    ] {
        run(bald(entry, &t.path("debug.exe")).args(["-m", emulation, accepted]).arg(object));
        let error = run_err(bald(entry, &t.path("rejected.exe")).args(["-m", emulation, rejected]).arg(object));
        assert!(error.contains(&format!("unrecognized option: {rejected}")), "{error}");
    }
}

/// GNU ld's `--disable-reloc-section` keeps the base relocations of an
/// executable that exports anything, as it does a DLL's.
#[test]
fn gnu_disable_reloc_section_keeps_an_exporting_executables_relocations() {
    let Some(t) = P::with_tools() else { return };
    let plain = t.cc("plain.c", "int x; int *p = &x; int entry(void){return *p;}\n");
    // A MinGW object's `-export:` directive; GNU ld ignores MSVC's `/EXPORT:`.
    let exporting = t.cc_target(
        "x86_64-w64-windows-gnu",
        "exporting.c",
        "int x; int *p = &x; __declspec(dllexport) int entry(void){return *p;}\n",
    );
    let stripped = |path: &Path| readobj(&["--file-headers"], path).contains("IMAGE_FILE_RELOCS_STRIPPED");
    for (name, object, extra, keeps) in [
        ("plain.exe", &plain, None, false),
        ("dllexport.exe", &exporting, None, true),
        ("export-all.exe", &plain, Some("--export-all-symbols"), true),
    ] {
        let exe = t.path(name);
        run(bald("entry", &exe).args(["-m", "i386pep", "--disable-reloc-section"]).args(extra).arg(object));
        assert_eq!(stripped(&exe), !keeps, "{name}");
        assert_eq!(header_field(&exe, "BaseRelocationTableRVA") != "0x0", keeps, "{name}");
    }
}

/// `--image-base` is shared with ELF's `-Ttext-segment` plumbing, but on a
/// PE link it must reach both the optional header and absolute relocations.
#[test]
fn explicit_image_base_reaches_pe_header() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("base.c", "int entry(void){ return 0; }\n");
    let exe = t.path("base.exe");
    run(bald("entry", &exe).args(["--image-base", "0x180000000"]).arg(&o));
    assert_eq!(header_field(&exe, "ImageBase"), "0x180000000");
}

/// Independent objects use overlapping type numbers for unrelated records.
/// The final TPI must deduplicate shared types, and both modules' locals must
/// refer to the same remapped complete record (including optimized inlinees).
#[test]
fn pdb_merges_types_and_remaps_module_symbols() {
    bald_test_support_host_tools::skip_unless!(tools(), "skipping: tools unavailable");
    for optimization in ["-O0", "-O2"] {
        let t = P::new();
        fs::write(
            t.path("shared.h"),
            "struct Shared { int value; Shared *next; };\n\
             enum class Choice : unsigned { First=1, Second=2 };\n\
             struct Nested { Shared item; Choice choice; int values[3]; };\n\
             inline int increment(int value) { return value+1; }\n",
        )
        .unwrap();
        let flags = [optimization, "-g", "-gcodeview"];
        let a = t.cc_flags(
            "x86_64-pc-windows-msvc",
            "first.cpp",
            "#include \"shared.h\"\nextern int helper(Shared*);\n\
             extern \"C\" int entry(){ Shared local={41,nullptr}; return helper(&local); }\n",
            &flags,
        );
        let b = t.cc_flags("x86_64-pc-windows-msvc", "second.cpp",
            "struct Extra { double a; long long b; }; Extra extra;\n\
             #include \"shared.h\"\n\
             int helper(Shared *value){ Nested local={*value,Choice::Second,{1,2,3}}; return increment(local.item.value); }\n", &flags);
        let image = t.path("merged.exe");
        let pdb = t.path("merged.pdb");
        let link = || run(bald("entry", &image).arg("--pdb").arg(&pdb).args([&a, &b]));
        link();
        let before = fs::read(&pdb).unwrap();
        let types = pdb_stream(&before, 2);
        let ids = pdb_stream(&before, 4);
        assert!(Le::get_at::<u32>(&types, 12) > 0x1000);
        assert!(Le::get_at::<u32>(&ids, 12) > 0x1000);
        let shared: Vec<u32> = codeview_records(&types, 56, types.len())
            .zip(0x1000u32..)
            .filter(|(record, _)| {
                read_u16(record, 2) == 0x1505 && record[6] & 0x80 == 0 && record.windows(7).any(|v| v == b"Shared\0")
            })
            .map(|(_, index)| index)
            .collect();
        assert_eq!(shared.len(), 1, "shared complete type was not deduplicated");
        let dbi = pdb_stream(&before, 3);
        let global = pdb_stream(&before, read_u16(&dbi, 12));
        let public = pdb_stream(&before, read_u16(&dbi, 16));
        let records = pdb_stream(&before, read_u16(&dbi, 20));
        let mut refs = 0;
        for h in global[16..16 + Le::get_at::<u32>(&global, 8) as usize].as_chunks::<8>().0 {
            let offset = Le::get_at::<u32>(h, 0) as usize - 1;
            let record = &records[offset..];
            if read_u16(record, 2) == 0x1125 {
                let module = read_u16(record, 12);
                let target = pdb_stream(&before, 6 + module);
                let target = &target[Le::get_at::<u32>(record, 8) as usize..];
                assert_eq!(read_u16(target, 2), 0x1110);
                let end = record[14..].iter().position(|&v| v == 0).unwrap();
                assert_eq!(&record[14..14 + end], &target[39..39 + end]);
                refs += 1;
            }
        }
        assert!(refs >= 2);
        let address_start = 28 + Le::get_at::<u32>(&public, 0) as usize;
        let mut previous = (0, 0);
        for offset in public[address_start..].as_chunks::<4>().0 {
            let record = &records[Le::get_at::<u32>(offset, 0) as usize..];
            assert_eq!(read_u16(record, 2), 0x110e);
            let address = (read_u16(record, 12), Le::get_at::<u32>(record, 8));
            assert!(address >= previous);
            previous = address;
        }
        assert!(Le::get_at::<u32>(&dbi, 28) >= 4 + 28 * 2);
        let optional =
            64 + [24, 28, 32, 36, 40, 52].into_iter().map(|at| Le::get_at::<u32>(&dbi, at) as usize).sum::<usize>();
        let headers = pdb_stream(&before, read_u16(&dbi, optional + 10));
        let image_bytes = fs::read(&image).unwrap();
        let pe = Le::get_at::<u32>(&image_bytes, 0x3c) as usize;
        let section_start = pe + 24 + read_u16(&image_bytes, pe + 20);
        assert_eq!(headers, image_bytes[section_start..section_start + read_u16(&image_bytes, pe + 6) * 40]);
        let mut modi = 64;
        let mut shared_udt_offsets = Vec::new();
        for module in [7, 8] {
            let symbols = pdb_stream(&before, module);
            let symbol_size = Le::get_at::<u32>(&dbi, modi + 36) as usize;
            let mut shared_local = false;
            for record in codeview_records(&symbols, 4, symbol_size) {
                let kind = read_u16(record, 2);
                // File-scope type names live once in the global records.
                assert!(
                    !(kind == 0x1108 && record[8..].starts_with(b"Shared\0")),
                    "module {module} repeats a global S_UDT"
                );
                if kind == 0x113e && record[10..].starts_with(b"local\0") && module == 7 {
                    assert_eq!(Le::get_at::<u32>(record, 4), shared[0]);
                    shared_local = true;
                }
            }
            // The module references them through its global-reference list.
            let references = symbol_size + Le::get_at::<u32>(&dbi, modi + 44) as usize;
            let size = Le::get_at::<u32>(&symbols, references) as usize;
            assert_eq!(references + 4 + size, symbols.len());
            let shared_udt = symbols[references + 4..]
                .as_chunks::<4>()
                .0
                .iter()
                .map(|offset| Le::get_at::<u32>(offset, 0) as usize)
                .find(|&offset| {
                    read_u16(&records[offset..], 2) == 0x1108 && records[offset + 8..].starts_with(b"Shared\0")
                });
            let shared_udt = shared_udt.unwrap_or_else(|| panic!("module {module} lacks its shared S_UDT reference"));
            assert_eq!(Le::get_at::<u32>(&records[shared_udt..], 4), shared[0]);
            shared_udt_offsets.push(shared_udt);
            assert!(module != 7 || shared_local, "module {module} lacks remapped shared type symbols");
            modi += 64;
            for _ in 0..2 {
                modi += dbi[modi..].iter().position(|&b| b == 0).unwrap() + 1;
            }
            modi = modi.next_multiple_of(4);
        }
        assert_eq!(shared_udt_offsets[0], shared_udt_offsets[1], "shared S_UDT was not deduplicated");
        if has("llvm-pdbutil") {
            let text = pdbutil(
                &[
                    "dump",
                    "-types",
                    "-ids",
                    "-symbols",
                    "-l",
                    "-globals",
                    "-publics",
                    "-section-contribs",
                    "-section-map",
                    "-section-headers",
                ],
                &pdb,
            );
            for expected in [
                "S_PROCREF",
                "LF_STRUCTURE",
                "LF_FUNC_ID",
                "LF_BUILDINFO",
                "S_GPROC32",
                "S_LOCAL",
                "Shared",
                "line/addr entries",
            ] {
                assert!(text.contains(expected), "missing {expected}: {text}");
            }
            assert!(!text.contains("IPI stream not present"), "{text}");
            assert!(!text.contains("S_GPROC32_ID"), "procedure IDs must become type references");
            if optimization == "-O2" {
                assert!(text.contains("S_INLINESITE"), "missing inline debug records: {text}");
            }
        }
        link();
        assert_eq!(fs::read(&pdb).unwrap(), before, "PDB merge must be deterministic");
    }
}

/// lld-link's PDB public is a function when its COFF symbol has the
/// function type: a MinGW import library's thunk (`Sleep`, plain `.text`
/// code with no type) is not. GNU ld's `--pdb` takes the section instead,
/// so in a GNU-style link every public in code is a function.
#[test]
fn pdb_public_function_flags_follow_each_linker() {
    let kernel32 = Path::new("/usr/x86_64-w64-mingw32/lib/libkernel32.a");
    bald_test_support_host_tools::skip_unless!(
        tools() && has("llvm-pdbutil") && kernel32.exists(),
        "skipping: tools or MinGW libkernel32.a unavailable"
    );
    let t = P::new();
    // Public function flags come from COFF symbols, independently of CodeView.
    // GNU ld 2.44 can omit all publics for path-dependent CodeView records.
    let object = t.cc_target(
        "x86_64-w64-mingw32",
        "m.c",
        "__declspec(dllimport) void __stdcall Sleep(unsigned);\n\
         void __stdcall ExitProcess(unsigned);\n\
         int start(void){ Sleep(0); ExitProcess(3); return 0; }\n",
    );
    let flags = |command: &mut Command, pdb: &Path| {
        run(command.arg(&object).arg(kernel32));
        let publics = pdbutil(&["dump", "--publics"], pdb);
        let lines: Vec<&str> = publics.lines().map(str::trim).collect();
        ["start", "Sleep", "ExitProcess"].map(|name| {
            let at = lines
                .iter()
                .position(|line| line.ends_with(&format!("`{name}`")))
                .unwrap_or_else(|| panic!("no public {name} from {command:?}:\n{publics}"));
            lines[at + 1].split(',').next().unwrap().to_owned()
        })
    };
    let gnu_pdb = t.path("gnu.pdb");
    let gnu = flags(bald("start", &t.path("gnu.exe")).args(["-m", "i386pep", "--pdb"]).arg(&gnu_pdb), &gnu_pdb);
    assert_eq!(gnu, ["flags = function"; 3], "{gnu:?}");
    if let Some(reference) = reference_mingw_ld() {
        let ld_pdb = t.path("ld.pdb");
        let ld = flags(
            Command::new(&reference)
                .args(["-e", "start", "-o"])
                .arg(t.path("ld.exe"))
                .arg(format!("--pdb={}", ld_pdb.display())),
            &ld_pdb,
        );
        assert_eq!(gnu, ld);
    }
    let lld_pdb = t.path("lld.pdb");
    let lld_link = |command: &mut Command| {
        flags(
            command
                .args(["/entry:start", "/subsystem:console", "/debug"])
                .path_arg("/out", &t.path("lld.exe"))
                .path_arg("/pdb", &lld_pdb),
            &lld_pdb,
        )
    };
    let bald = lld_link(&mut t.as_lld_link());
    assert_eq!(bald, ["flags = function", "flags = none", "flags = none"], "{bald:?}");
    assert_eq!(bald, lld_link(&mut reference_lld(Flavor::LldLink)));
}

/// A public too long for one CodeView record (64 KiB at most) keeps its
/// first 65265 bytes, as lld-link writes it, rather than failing the link.
#[test]
fn pdb_publics_truncate_overlong_names() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let long = format!("long_{}", "x".repeat(70_000));
    let object = t.cc("long.s", &format!(".text\n.globl entry\nentry:\nret\n.globl {long}\n{long}:\nret\n"));
    let publics = |command: &mut Command, name: &str| {
        let pdb = t.path(&format!("{name}.pdb"));
        run(command
            .args(["/entry:entry", "/subsystem:console", "/debug", "/nodefaultlib"])
            .arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()))
            .path_arg("/pdb", &pdb)
            .arg(&object));
        pdbutil(&["dump", "--publics", "--public-extras"], &pdb)
    };
    let bald = publics(&mut t.as_lld_link(), "bald");
    let record = format!("S_PUB32 [size = 65280] `long_{}`", "x".repeat(65260));
    assert!(bald.contains(&record), "{}", &bald[..bald.len().min(400)]);
    assert_eq!(bald, publics(&mut reference_lld(Flavor::LldLink), "lld"));
}

/// An incremental PDB patch replaces or retires a public whose name its
/// record cuts short, leaving the publics a fresh link writes, not a stale
/// duplicate.
#[test]
fn incremental_pdb_patches_replace_overlong_publics() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let long = "L".repeat(70_000);
    let big = format!("int big(void) __asm__(\"{long}\");\n");
    let versions = [
        format!("{big}int big(void){{ return 1; }}\nint start(void){{ return 0; }}\n"),
        format!(
            "{big}int pad(void){{ return 7; }}\nint big(void){{ return 2 + pad(); }}\nint start(void){{ return 0; }}\n"
        ),
        "int start(void){ return 0; }\nint other(void){ return 5; }\n".to_owned(),
    ];
    let publics = |object: &Path, name: &str, incremental: bool| {
        let pdb = t.path(&format!("{name}.pdb"));
        let mut command = bald("start", &t.path(&format!("{name}.exe")));
        command.args(["-m", "i386pep"]).arg(format!("--pdb={}", pdb.display())).arg(object).env_remove("BALD_CACHE");
        // Compare the same reserved geometry. A non-incremental GNU image
        // can omit empty .data/.bss and their synthetic boundary publics.
        command.arg("--incremental");
        if !incremental {
            command.env("BALD_CACHE", "0");
        }
        run(&mut command);
        let dump = pdbutil(&["dump", "--publics"], &pdb);
        let mut names: Vec<String> = dump
            .lines()
            .filter_map(|line| line.split_once("S_PUB32 ").map(|(_, rest)| rest))
            .map(|line| line.split('`').nth(1).unwrap_or_default().to_owned())
            .collect();
        names.sort();
        names
    };
    for src in &versions {
        let object = t.cc_flags("x86_64-w64-mingw32", "v.c", src, &["-g", "-O1"]);
        let patched = publics(&object, "inc", true);
        let fresh = publics(&object, "fresh", false);
        // Name lengths keep a failure's message short.
        let lengths = |names: &[String]| names.iter().map(String::len).collect::<Vec<_>>();
        assert!(!fresh.is_empty());
        assert_eq!(lengths(&patched), lengths(&fresh));
        assert!(patched == fresh);
    }
}

fn fpo_dump(t: &P, command: &mut Command, name: &str, objects: &[PathBuf]) -> String {
    let pdb = t.path(&format!("{name}.pdb"));
    run(command
        .args(["/entry:entry", "/subsystem:console", "/debug", "/nodefaultlib"])
        .args(["/machine:x86", "/safeseh:no"])
        .arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()))
        .path_arg("/pdb", &pdb)
        .args(objects));
    pdbutil(&["dump", "-fpo"], &pdb)
}

/// x86 objects describe frame-pointer-omitted frames in DEBUG_S_FRAMEDATA:
/// the PDB carries them, by RVA, in the New FPO stream debuggers unwind
/// with, as lld-link writes it.
#[test]
fn i386_pdbs_carry_new_fpo_frame_data() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let object = t.cc_flags(
        "i686-pc-windows-msvc",
        "fpo.c",
        "int __stdcall mix(int *p, int n) { int s = 0; for (int i = 0; i < n; i++)\n\
         s += p[i] * (s | 1); return s; }\n\
         int entry(void) { int v[3] = {1, 2, 3}; return mix(v, 3); }\n",
        &["-O2", "-g", "-gcodeview"],
    );
    let bald = fpo_dump(&t, &mut t.as_lld_link(), "bald", std::slice::from_ref(&object));
    assert!(bald.contains("$T0 .raSearch = $eip $T0 ^ = $esp $T0 4 + ="), "{bald}");
    assert_eq!(bald, fpo_dump(&t, &mut reference_lld(Flavor::LldLink), "lld", &[object]));
}

/// The New FPO stream lists frames by RVA, which a relink's patch does not
/// rewrite: after an edit moves and grows a function, the PDB's frame data
/// must still describe the new code, as a fresh link's does.
#[test]
fn i386_incremental_relinks_keep_fpo_frame_data_current() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let object = |body: &str| {
        t.cc_flags(
            "i686-pc-windows-msvc",
            "a.c",
            &format!(
                "int __declspec(noinline) f(int x) {{ int r = 0; for (int i = 0; i < x; i++) {{ {body} }} return r; }}\n\
                 int __declspec(noinline) g(int x) {{ return x + 1; }}\n\
                 int entry(void) {{ return f(5) + g(2); }}\n"
            ),
            &["-O2", "-g", "-gcodeview"],
        )
    };
    let dump = |name: &str, object: &Path| {
        let mut command = t.as_lld_link();
        command.arg("/incremental").env_remove("BALD_CACHE");
        fpo_dump(&t, &mut command, name, &[object.to_path_buf()])
    };
    dump("inc", &object("r += i * x; r ^= (r << 3) + x * 77 - i % 5;"));
    let grown = object("r += i * x; r ^= (r << 3) + x * 77 - i % 5; r += r / 3; r ^= r >> 7; r += x * i * 13;");
    let patched = dump("inc", &grown);
    assert!(patched.contains("$T0 .raSearch"), "{patched}");
    assert_eq!(patched, dump("fresh", &grown));
}

/// The same for a patch that changes a function where it is: its frames now
/// cover less code.
#[test]
fn i386_patches_in_place_rewrite_fpo_frame_data() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let object = |adds: usize| {
        let body = "volatile int v = x; ".to_owned() + &"v += 3; ".repeat(adds);
        t.cc_flags(
            "i686-pc-windows-msvc",
            "a.c",
            &format!(
                "int f(int x) {{ {body} return v; }}\n\
                 int g(int x) {{ volatile int v = x; return v; }}\n\
                 int entry(void) {{ return f(5) + g(2); }}\n"
            ),
            &["-O1", "-g", "-gcodeview", "-ffunction-sections", "-fno-inline"],
        )
    };
    let link = |name: &str, object: &Path| {
        let mut command = t.as_lld_link();
        command.args(["/incremental", "--stats"]).env_remove("BALD_CACHE");
        command.args(["/entry:entry", "/subsystem:console", "/debug", "/nodefaultlib", "/machine:x86", "/safeseh:no"]);
        command.arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()));
        let pdb = t.path(&format!("{name}.pdb"));
        let out = command.path_arg("/pdb", &pdb).arg(object).output().unwrap();
        let log = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{log}");
        (pdbutil(&["dump", "-fpo"], &pdb), log)
    };
    let (before, _) = link("inc", &object(6));
    let shrunk = object(5);
    let (patched, log) = link("inc", &shrunk);
    assert!(log.contains("patch-link:"), "{log}");
    assert_ne!(patched, before);
    assert_eq!(patched, link("fresh", &shrunk).0);
}

/// An overridden weak function's frame data name the code that overrides it, as
/// in LLD's PDB. A patch of either object must keep what the other one says.
#[test]
fn i386_patches_keep_the_frame_data_of_overridden_functions() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let object = |name: &str, source: String| {
        let flags = ["-O1", "-g", "-gcodeview", "-ffunction-sections", "-fno-inline"];
        t.cc_flags("i686-pc-windows-msvc", name, &source, &flags)
    };
    let body = |adds: usize| "volatile int v = x; ".to_owned() + &"v += 3; ".repeat(adds) + "return v;";
    let strong =
        |adds| object("strong.c", format!("int f(int x) {{ {} }}\nint entry(void) {{ return f(5); }}\n", body(adds)));
    let weak = |adds| {
        object("weak.c", format!("__attribute__((weak)) int f(int x) {{ {} }}\nint g(int x) {{ {0} }}\n", body(adds)))
    };
    let link = |name: &str, objects: [&Path; 2]| {
        let mut command = t.as_lld_link();
        command.arg("/incremental").env_remove("BALD_CACHE");
        command.args(["/entry:entry", "/subsystem:console", "/debug", "/nodefaultlib", "/machine:x86", "/safeseh:no"]);
        command.arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()));
        let pdb = t.path(&format!("{name}.pdb"));
        run(command.path_arg("/pdb", &pdb).args(objects));
        pdbutil(&["dump", "-fpo"], &pdb)
    };
    let (mut first, mut second) = (strong(6), weak(9));
    link("inc", [&first, &second]);
    for (step, change) in [(true, 5), (false, 8), (true, 4)].into_iter().enumerate() {
        if change.0 {
            first = strong(change.1)
        } else {
            second = weak(change.1)
        }
        let relinked = link("inc", [&first, &second]);
        assert_eq!(relinked, link(&format!("fresh{step}"), [&first, &second]), "step {step}");
    }
}

/// libgcc's unwinder reads i386 MinGW's `.eh_frame` up to its first zero
/// length word: a relink whose edit shrinks an object's frame descriptions
/// must not leave zeros in its old slot, which hide every later FDE and
/// make the next `throw` terminate. Both patch paths must keep them all.
#[test]
fn i386_gnu_incremental_relinks_keep_every_eh_frame_record() {
    // As GCC's i386 MinGW objects all carry, C or C++.
    const UNWIND: &[&str] = &["-O2", "-funwind-tables"];
    let Some(t) = P::with_llvm("llvm-dwarfdump") else {
        return;
    };
    let caller = t.cc_flags("i686-w64-mingw32", "a.c", "int c1(int);\nint start(void) { return c1(2); }\n", UNWIND);
    let callee = |clobbers: &str| {
        let body = format!("int c1(int x) {{ __asm__ volatile(\"\" ::: {clobbers}); return x + 3; }}\n");
        t.cc_flags("i686-w64-mingw32", "c.c", &body, UNWIND)
    };
    let fdes = |image: &Path| run(Command::new("llvm-dwarfdump").arg("--eh-frame").arg(image)).matches(" FDE ").count();
    for replace in ["0", "1"] {
        let image = t.path(&format!("eh{replace}.exe"));
        let link = |callee: &Path| {
            run(bald("_start", &image)
                .args(["-m", "i386pe", "--incremental"])
                .args([callee, &caller])
                .env("BALD_CACHE", t.path(&format!("eh{replace}.cache")))
                .env("BALD_INTERNAL_TEST_PE_REPLACE", replace));
        };
        // Saved registers give the first version's FDE more CFA rows.
        link(&callee("\"ebx\", \"esi\", \"edi\", \"ebp\""));
        assert_eq!(fdes(&image), 2);
        link(&callee(""));
        assert_eq!(fdes(&image), 2, "replace {replace}");
    }
}

/// MSVC's x86 objects carry FPO_DATA records in `.debug$F`: the PDB's old
/// FPO stream takes them, relocated and in input order, as lld-link's does.
#[test]
fn i386_pdbs_carry_old_fpo_records() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let fpo = |name: &str, symbol: &str, fields: &str| {
        format!(
            ".section .debug$F,\"dr\"\n.long {symbol}@IMGREL\n{fields}\n.text\n\
             .globl {symbol}\n{symbol}:\nnop\nret\n# {name}\n"
        )
    };
    let objects =
        [("a.s", "_entry", ".long 2, 1\n.short 2, 0x0101"), ("b.s", "_helper", ".long 2, 4\n.short 8, 0x4103")]
            .map(|(name, symbol, fields)| t.cc_target("i686-pc-windows-msvc", name, &fpo(name, symbol, fields)));
    let bald = fpo_dump(&t, &mut t.as_lld_link(), "bald", &objects);
    assert!(bald.contains("00001000 |    2 |      1 |      2 |"), "{bald}");
    assert!(bald.contains("|   false |      Trap"), "{bald}");
    assert_eq!(bald, fpo_dump(&t, &mut reference_lld(Flavor::LldLink), "lld", &objects));
}

/// A procedure's S_SEPCODE scope keeps its place in the module stream, and
/// a record kind the writer does not know (S_POGODATA) becomes an S_SKIP,
/// as lld-link writes it, instead of failing the link.
#[test]
fn pdbs_keep_separated_code_and_skip_unknown_symbols() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    let object = t.cc(
        "sep.s",
        ".text\n.globl entry\nentry:\nret\ncold:\nret\n\
         .section .debug$S,\"dr\"\n.long 4, 0xf1, end-start\nstart:\n\
         .short 2f-1f\n1:\n.short 0x1110\n.long 0, 0, 0, 1, 0, 0, 0\n\
         .secrel32 entry\n.secidx entry\n.byte 0\n.asciz \"entry\"\n2:\n\
         .short 2f-1f\n1:\n.short 0x1132\n.long 0, 0, 1, 0\n\
         .secrel32 cold\n.secrel32 entry\n.secidx cold\n.secidx entry\n2:\n\
         .short 2, 6, 2, 6\n.short 2f-1f\n1:\n.short 0x115c\n.long 5, 6, 7\n2:\nend:\n",
    );
    let pdb = t.path("sep.pdb");
    run(t
        .as_lld_link()
        .args(["/entry:entry", "/subsystem:console", "/debug", "/nodefaultlib"])
        .path_arg("/out", &t.path("sep.exe"))
        .path_arg("/pdb", &pdb)
        .arg(&object));
    let symbols = pdbutil(&["dump", "-symbols", "-modi=0"], &pdb);
    let kinds: Vec<&str> = symbols
        .lines()
        .filter_map(|line| line.split_whitespace().nth(2))
        .filter(|word| word.starts_with("S_"))
        .collect();
    assert_eq!(kinds, ["S_OBJNAME", "S_GPROC32", "S_SEPCODE", "S_END", "S_END", "S_SKIP"], "{symbols}");
    // The procedure ends at the second S_END: the first closes S_SEPCODE.
    let last_end = symbols.lines().filter(|line| line.contains("S_END")).nth(1);
    let last_end = last_end.and_then(|line| line.split('|').next()).unwrap().trim();
    assert!(symbols.contains(&format!("parent = 0, end = {last_end},")), "{symbols}");
}

/// An unnamed PDB: GNU ld's `--pdb=` writes the output's base name with
/// `.pdb` in the working directory and records just that name; lld-link's
/// `/pdb:` is its default, beside the output.
#[test]
fn unnamed_pdbs_follow_each_linker() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc_target("x86_64-w64-mingw32", "m.c", "int start(void){ return 0; }\n");
    fs::create_dir(t.path("sub")).unwrap();
    let record = |image: &Path| -> String {
        let debug = readobj(&["--coff-debug-directory"], image);
        let line = debug.lines().find(|line| line.contains("PDBFileName"));
        line.unwrap_or_else(|| panic!("{debug}")).trim().to_owned()
    };
    run(bald("start", Path::new("sub/a.b.exe"))
        .current_dir(t.dir.path())
        .args(["-m", "i386pep", "--pdb="])
        .arg(&object));
    assert!(t.path("a.b.pdb").exists());
    assert!(!t.path("sub/a.b.pdb").exists());
    assert_eq!(record(&t.path("sub/a.b.exe")), "PDBFileName: a.b.pdb");
    run(t
        .as_lld_link()
        .current_dir(t.dir.path())
        .args(["/entry:start", "/subsystem:console", "/debug", "/pdb:"])
        .args(["/out:sub/l.exe"])
        .arg(&object));
    assert!(t.path("sub/l.pdb").exists());
    // lld-link records the PDB's absolute path, its `.` components removed.
    // Unix getcwd resolves symlinked temp roots. Windows canonicalize adds a
    // verbatim prefix that lld-link does not write into this record.
    let pdb = t.path("sub/l.pdb");
    let pdb = if cfg!(unix) { pdb.canonicalize().unwrap() } else { pdb };
    let expected = format!("PDBFileName: {}", pdb.display());
    assert_eq!(record(&t.path("sub/l.exe")), expected);
    run(t
        .as_lld_link()
        .current_dir(t.dir.path())
        .args(["/entry:start", "/subsystem:console", "/debug"])
        .args(["/out:sub/l.exe", "/pdb:./sub/./l.pdb"])
        .arg(&object));
    // Removing `.` rebuilds the path with native separators, as lld-link does.
    let dotted = if cfg!(unix) {
        expected
    } else {
        format!("PDBFileName: {}", t.dir.path().join("sub").join("l.pdb").display())
    };
    assert_eq!(record(&t.path("sub/l.exe")), dotted);
}

/// GNU ld 2.44 reads `SOURCE_DATE_EPOCH` for `--insert-timestamp` with
/// strtoull base 0: leading digits count, `0x` is hexadecimal, a leading `0`
/// octal, and a value without any digits is 0.
#[test]
fn insert_timestamp_reads_source_date_epoch_as_gnu_ld() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc_target("x86_64-w64-mingw32", "m.c", "int start(void){ return 0; }\n");
    for (epoch, stamp) in [("abc", "(0x0)"), ("42abc", "(0x2A)"), ("0x10", "(0x10)"), ("010", "(0x8)")] {
        let image = t.path("t.exe");
        run(bald("start", &image)
            .args(["-m", "i386pep", "--insert-timestamp"])
            .arg(&object)
            .env("SOURCE_DATE_EPOCH", epoch));
        let header = readobj(&["--file-headers"], &image);
        let line = header.lines().find(|line| line.contains("TimeDateStamp"));
        assert!(line.is_some_and(|line| line.ends_with(stamp)), "{epoch}: {header}");
    }
}

// LLVM 22 switched the GUID display from raw bytes to canonical notation.
fn has_fixed_build_id(text: &str) -> bool {
    text.lines().any(|line| {
        matches!(
            line.trim(),
            "PDBGUID: (00 00 34 12 00 00 00 00 00 00 00 00 00 00 00 00)"
                | "PDBGUID: {12340000-0000-0000-0000-000000000000}"
        )
    })
}

/// GNU ld's `--build-id` (any spelling) writes a debug directory with a
/// CodeView record and no PDB name, in `.buildid`; `0x<hex>` fixes the GUID
/// as GNU ld reads it, and `none` writes nothing.
#[test]
fn gnu_build_id_writes_a_codeview_record() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc_target("x86_64-w64-mingw32", "m.c", "int start(void){ return 0; }\n");
    let image = t.path("b.exe");
    let debug = |flag: &str| {
        run(bald("start", &image).args(["-m", "i386pep", flag]).arg(&object));
        readobj(&["--coff-debug-directory", "--sections"], &image)
    };
    for flag in ["--build-id", "-build-id", "--build-id=sha1", "--build-id=md5"] {
        let text = debug(flag);
        assert!(
            text.contains("Type: CodeView (0x2)")
                && text.contains("PDBSignature: 0x53445352")
                && text.contains("Name: .buildid"),
            "{flag}: {text}"
        );
    }
    let text = debug("--build-id=0x1234");
    assert!(has_fixed_build_id(&text), "{text}");
    let text = debug("--build-id=none");
    assert!(!text.contains("CodeView") && !text.contains(".buildid"), "{text}");
}

/// A GUID `--build-id=0x<hex>` fixes stays in the image and the PDB across
/// incremental relinks, re-placing or in place, as a fresh link writes it.
#[test]
fn gnu_build_id_guid_survives_incremental_pdb_relinks() {
    let Some(t) = P::with_tools() else { return };
    let image = t.path("q.exe");
    let pdb = t.path("q.pdb");
    for replace in ["1", "0"] {
        for src in [
            "int start(void){ return 3; }\n",
            "int start(void){ return 4; }\n",
            "int h(void){ return 5; }\nint start(void){ return h() + 4; }\n",
        ] {
            let object = t.cc_flags("x86_64-w64-mingw32", "q.c", src, &["-g"]);
            run(bald("start", &image)
                .args(["-m", "i386pep", "--incremental", "--build-id=0x1234"])
                .arg(format!("--pdb={}", pdb.display()))
                .arg(&object)
                .env_remove("BALD_CACHE")
                .env("BALD_INTERNAL_TEST_PE_REPLACE", replace));
            let text = readobj(&["--coff-debug-directory"], &image);
            assert!(has_fixed_build_id(&text), "{replace} {src}: {text}");
            let summary = pdbutil(&["dump", "-summary"], &pdb);
            assert!(summary.contains("GUID: {12340000-0000-0000-0000-000000000000}"), "{replace} {src}: {summary}");
        }
    }
}

fn build_id_guid(image: &Path) -> String {
    let text = readobj(&["--coff-debug-directory"], image);
    let line = text.lines().find(|line| line.contains("PDBGUID"));
    line.expect("a CodeView record").trim().to_owned()
}

fn gnu_build_id_link(t: &P, style: &str, out: &str, incremental: bool, inputs: &[&Path]) -> String {
    let mut command = bald("start", &t.path(out));
    command.args(["-m", "i386pep", style, "--stats"]).args(inputs);
    if incremental {
        command.arg("--incremental").env_remove("BALD_CACHE");
    }
    link_log(&mut command)
}

/// Without a PDB, a re-placing patch gives the image the build-ID GUID a
/// fresh link of its inputs hashes, and keeps one `--build-id=0x<hex>` fixes.
#[test]
fn gnu_build_id_guid_after_replacing_patches_matches_a_fresh_link() {
    let Some(t) = P::with_tools() else { return };
    let a = t.cc_target("x86_64-w64-mingw32", "a.c", "int a(void){ return 1; }\n");
    for style in ["--build-id", "--build-id=0x1234"] {
        let _ = fs::remove_file(t.cache_dir("q.exe").join("q.exe.bald-cache"));
        for n in 1..=3 {
            // Each edit adds a function, so the patch re-places the object.
            let pads: String = (0..n).map(|i| format!("int p{i}(void){{ return {i}; }}\n")).collect();
            let src = format!("int a(void);\n{pads}int start(void){{ return a() + {n}; }}\n");
            let q = t.cc_target("x86_64-w64-mingw32", "q.c", &src);
            let inputs = [a.as_path(), q.as_path()];
            let log = gnu_build_id_link(&t, style, "q.exe", true, &inputs);
            assert!(n == 1 || log.contains("patch-link"), "{style} {n}: {log}");
            gnu_build_id_link(&t, style, "fresh.exe", false, &inputs);
            let patched = build_id_guid(&t.path("q.exe"));
            assert_eq!(patched, build_id_guid(&t.path("fresh.exe")), "{style} {n}");
            if style != "--build-id" {
                assert!(has_fixed_build_id(&patched), "{patched}");
            }
        }
    }
}

/// Adding an import refreshes the hashed build-ID GUID in the order a full
/// link meets the imports, whether a selection proof permits a patch or
/// the linker rebuilds. The diagnostic that declines a patch is incidental.
#[test]
fn gnu_build_id_guid_after_a_new_import_matches_a_fresh_link() {
    let Some(t) = P::with_tools() else { return };
    let Some(lib) = t.import_lib("other", &["ext_a", "ext_b"]) else {
        eprintln!("skipping: llvm-dlltool unavailable");
        return;
    };
    let main = t.cc_target("x86_64-w64-mingw32", "m.c", "int util(int); int start(void){ return util(1); }");
    let util = |imports: &[&str]| {
        let decls: String = (imports.iter()).map(|i| format!("__declspec(dllimport) int {i}(int);")).collect();
        let calls: String = imports.iter().map(|i| format!("*{i}(v)")).collect();
        let src = format!("{decls}int util(int v){{ return 3{calls}; }}");
        t.cc_target("x86_64-w64-mingw32", "u.c", &src)
    };
    let link = |out: &str, incremental: bool, util: &Path| {
        gnu_build_id_link(&t, "--build-id", out, incremental, &[&main, util, &lib])
    };
    link("q.exe", true, &util(&["ext_a"]));
    let old_guid = build_id_guid(&t.path("q.exe"));
    let u = util(&["ext_a", "ext_b"]);
    let log = link("q.exe", true, &u);
    assert!(!log.contains("null-link"), "{log}");
    assert_ne!(old_guid, build_id_guid(&t.path("q.exe")));
    link("fresh.exe", false, &u);
    assert_eq!(build_id_guid(&t.path("q.exe")), build_id_guid(&t.path("fresh.exe")));
}

/// A patch that pulls in archive members for an image whose build-ID GUID
/// hashes the objects links in full: the hash mixes them in a full link's
/// order, where the new members need not come last. The image's GUID stays
/// a fresh link's.
#[test]
fn build_id_guid_after_pulling_members_matches_a_fresh_link() {
    let Some(t) = P::with_llvm("llvm-lib") else {
        return;
    };
    let main = t.cc("m.c", "int f(int);int g(int);int start(void){return f(1)+g(2);}");
    let caller = t.cc("c.c", "int mb(int);int g(int x){return mb(x)+1;}");
    let members = [
        t.cc("mc.c", "int mc(int x){return x*9;}"),
        t.cc("ma.c", "int ma(int x){return x*5;}"),
        t.cc("mb.c", "int mb(int x){return x*7;}"),
    ];
    // llvm-lib's index lists names sorted, so a patch meets ma before mc.
    let lib = t.llvm_lib("lib.lib", &members.each_ref().map(PathBuf::as_path));
    let a = |src: &str| t.cc("a.c", src);
    let link = |out: &str, incremental: bool, a: &Path| {
        let mut command = Command::new(bald_test_support_base::bald_executable());
        command
            .args(["--no-fork", "--stats", "/build-id", "/entry:start"])
            .args(["/subsystem:console", "/nodefaultlib", "/opt:noref"])
            .arg(format!("/out:{}", t.path(out).display()))
            .args([&main, a, &caller, &lib]);
        if incremental {
            command.arg("/incremental").env_remove("BALD_CACHE");
        }
        link_log(&mut command)
    };
    link("q.exe", true, &a("int f(int x){return x+3;}"));
    let a = a("int ma(int);int mc(int);int f(int x){return ma(x)+mc(x)+3;}");
    let log = link("q.exe", true, &a);
    link("fresh.exe", false, &a);
    assert_eq!(build_id_guid(&t.path("q.exe")), build_id_guid(&t.path("fresh.exe")), "{log}");
}

/// GNU ld's `-x` leaves the inputs' local symbols out of the COFF symbol
/// table, `--retain-symbols-file` lists only the names it holds, and `-N`
/// makes `.text` writable.
#[test]
fn gnu_discard_retain_and_omagic_apply_to_pe() {
    let Some(t) = P::with_llvm("llvm-nm") else {
        return;
    };
    let object = t.cc_flags(
        "x86_64-w64-mingw32",
        "m.c",
        "static int __attribute__((noinline, used)) local(int x) { return x * 7; }\n\
         int global(int x) { return local(x); }\n\
         int start(void) { return global(6); }\n",
        &["-O1"],
    );
    fs::write(t.path("keep.txt"), "global\n").unwrap();
    let image = t.path("x.exe");
    let link = |flags: &[&str]| {
        run(bald("start", &image).args(["-m", "i386pep"]).args(flags).arg(&object));
        run(Command::new("llvm-nm").arg(&image))
    };
    let named = |symbols: &str, name: &str| (symbols.lines()).any(|line| line.split_whitespace().last() == Some(name));
    let symbols = link(&[]);
    assert!(named(&symbols, "local") && named(&symbols, "start"), "{symbols}");
    for flag in ["-x", "--discard-all"] {
        let symbols = link(&[flag]);
        assert!(
            !named(&symbols, "local") && named(&symbols, "global") && named(&symbols, "start"),
            "{flag}: {symbols}"
        );
    }
    let keep = format!("--retain-symbols-file={}", t.path("keep.txt").display());
    let symbols = link(&[&keep]);
    assert_eq!(symbols.lines().count(), 1, "{symbols}");
    assert!(named(&symbols, "global"), "{symbols}");
    let text_flags = |flags: &[&str]| {
        link(flags);
        let sections = readobj(&["--sections"], &image);
        let text = sections.split("Name: .text").nth(1).unwrap().to_owned();
        text.split("Section {").next().unwrap().contains("IMAGE_SCN_MEM_WRITE")
    };
    assert!(!text_flags(&[]));
    assert!(text_flags(&["-N"]) && text_flags(&["--omagic"]));
}

/// An incremental relink stamps the `SOURCE_DATE_EPOCH` it runs under, as a
/// full link would: unchanged inputs and an in-place edit alike.
#[test]
fn insert_timestamp_follows_source_date_epoch_across_relinks() {
    let Some(t) = P::with_tools() else { return };
    let a = t.cc_target("x86_64-w64-mingw32", "a.c", "int f(void);\nint start(void){ return f(); }\n");
    let image = t.path("t.exe");
    for (epoch, stamp, b) in [
        ("100", "(0x64)", "int f(void){ return 4; }\n"),
        ("300", "(0x12C)", "int f(void){ return 4; }\n"),
        ("500", "(0x1F4)", "int f(void){ return 5; }\n"),
    ] {
        let b = t.cc_target("x86_64-w64-mingw32", "b.c", b);
        run(bald("start", &image)
            .args(["-m", "i386pep", "--incremental", "--insert-timestamp"])
            .args([&a, &b])
            .env("SOURCE_DATE_EPOCH", epoch));
        let header = readobj(&["--file-headers"], &image);
        let line = header.lines().find(|line| line.contains("TimeDateStamp"));
        assert!(line.is_some_and(|line| line.ends_with(stamp)), "{epoch}: {header}");
    }
}

/// An incremental relink whose edit defines the entry symbol the last link
/// lacked starts at it, as a fresh link (and GNU ld) does, not at the
/// `.text` fallback the last link chose.
#[test]
fn incremental_relink_defining_a_missing_entry_starts_there() {
    let Some(t) = P::with_tools() else { return };
    let image = t.path("i.exe");
    let link = |src: &str, out: &Path, incremental: bool| {
        let object = t.cc_flags("x86_64-w64-mingw32", "i.c", src, &["-O1"]);
        let mut command = bald("mymain", out);
        command.args(["-m", "i386pep"]).arg(&object);
        if incremental {
            command.arg("--incremental");
        }
        output_ok(&mut command, "bald")
    };
    let output = link("int other(void){ return 1; }\n", &image, true);
    assert!(stderr(&output).contains("cannot find entry symbol mymain"), "{}", stderr(&output));
    assert_eq!(header_field(&image, "AddressOfEntryPoint"), "0x1000");
    let edited = "int other(void){ return 1; }\nint mymain(void){ return 3; }\n";
    link(edited, &image, true);
    link(edited, &t.path("fresh.exe"), false);
    let entry = header_field(&image, "AddressOfEntryPoint");
    assert_ne!(entry, "0x1000");
    assert_eq!(entry, header_field(&t.path("fresh.exe"), "AddressOfEntryPoint"));
}

/// A module's S_OBJNAME is the object's own record, as lld-link and GNU
/// ld copy it, not the path the link read it from.
#[test]
fn pdb_object_names_come_from_the_object() {
    let Some(t) = P::with_llvm("llvm-pdbutil") else {
        return;
    };
    for (target, link) in [("x86_64-pc-windows-msvc", true), ("x86_64-w64-mingw32", false)] {
        let object = t.cc_flags(target, "o.c", "int start(void){ return 0; }\n", &["-g", "-gcodeview"]);
        let moved = t.path("moved.obj");
        fs::copy(&object, &moved).unwrap();
        let pdb = t.path("o.pdb");
        let mut command = if link {
            let mut command = t.as_lld_link();
            command
                .args(["/entry:start", "/subsystem:console", "/debug"])
                .path_arg("/out", &t.path("o.exe"))
                .path_arg("/pdb", &pdb);
            command
        } else {
            let mut command = bald("start", &t.path("o.exe"));
            command.args(["-m", "i386pep"]).arg(format!("--pdb={}", pdb.display()));
            command
        };
        run(command.arg(&moved));
        let symbols = pdbutil(&["dump", "--symbols"], &pdb);
        let names: Vec<&str> = symbols
            .lines()
            .filter(|line| line.contains("S_OBJNAME"))
            .filter_map(|line| line.split('`').nth(1))
            .collect();
        let expected = object.display().to_string();
        assert_eq!(names, [expected.as_str(), "* Linker *"], "{target}");
    }
}

#[test]
fn pdb_indexes_only_the_selected_comdat_function() {
    let Some(t) = P::with_tools() else { return };
    fs::write(t.path("common.h"), "inline __declspec(noinline) int common(int value) { return value + 1; }\n").unwrap();
    let flags = ["-O0", "-g", "-gcodeview"];
    let a = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "first.cpp",
        "#include \"common.h\"\nextern int second();\nextern \"C\" int entry() { return common(second()); }\n",
        &flags,
    );
    let b = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "second.cpp",
        "#include \"common.h\"\nint second() { return common(40); }\n",
        &flags,
    );
    let pdb = t.path("comdat.pdb");
    run(bald("entry", &t.path("comdat.exe")).arg("--pdb").arg(&pdb).args([a, b]));
    let bytes = fs::read(pdb).unwrap();
    let dbi = pdb_stream(&bytes, 3);
    let global = pdb_stream(&bytes, read_u16(&dbi, 12));
    let records = pdb_stream(&bytes, read_u16(&dbi, 20));
    let common_refs = global[16..16 + Le::get_at::<u32>(&global, 8) as usize]
        .as_chunks::<8>()
        .0
        .iter()
        .filter(|&h| {
            let record = &records[Le::get_at::<u32>(h, 0) as usize - 1..];
            read_u16(record, 2) == 0x1125 && record[14..].starts_with(b"common\0")
        })
        .count();
    assert_eq!(common_refs, 1, "discarded COMDAT must not contribute a procedure reference");
}

#[test]
fn failed_image_or_pdb_write_cleans_up_both_outputs() {
    let Some(t) = P::with_tools() else { return };
    let object =
        t.cc_flags("x86_64-pc-windows-msvc", "cleanup.c", "int entry(void) { return 42; }", &["-g", "-gcodeview"]);
    for fail_image in [false, true] {
        for previous in [false, true] {
            let directory = t.path(&format!("failure-{fail_image}-{previous}"));
            fs::create_dir(&directory).unwrap();
            let image = directory.join("app.exe");
            let pdb = directory.join("app.pdb");
            let (blocked, other) = if fail_image { (&image, &pdb) } else { (&pdb, &image) };
            fs::create_dir(blocked).unwrap();
            let sentinel = blocked.join("keep");
            fs::write(&sentinel, b"previous contents").unwrap();
            if previous {
                fs::write(other, b"previous artifact").unwrap();
            }
            let output = Command::new(env!("CARGO_BIN_EXE_bald"))
                .args([
                    "--no-fork",
                    "/machine:x64",
                    "/entry:entry",
                    "/subsystem:console",
                    "/nodefaultlib",
                    "/debug:full",
                ])
                .env("BALD_THREADS", "2")
                .path_arg("/out", &image)
                .path_arg("/pdb", &pdb)
                .arg(&object)
                .output()
                .unwrap();
            assert!(!output.status.success());
            if previous {
                assert_eq!(fs::read(other).unwrap(), b"previous artifact");
            } else {
                assert!(!other.exists(), "failed link left {} behind: {output:?}", other.display());
            }
            assert_eq!(fs::read(sentinel).unwrap(), b"previous contents");
        }
    }
}

/// A compiler PDB this link's objects share with other links (Godot's MSVC
/// build compiles every object into one `vc140.pdb`) grows when another
/// link's object is recompiled. With none of its own objects changed, the
/// link patches: what it copied from that PDB is all still there.
#[test]
fn a_shared_compiler_pdb_another_link_grew_keeps_the_patch() {
    bald_test_support_host_tools::skip_unless!(has("cl.exe"), "skipping: MSVC compiler unavailable");
    let t = P::new();
    let compiler_pdb = t.path("shared.pdb");
    let compile = |name: &str, source: &str| {
        let cpp = t.path(&format!("{name}.cpp"));
        fs::write(&cpp, source).unwrap();
        run(Command::new("cl.exe")
            .args(["/nologo", "/c", "/Zi", "/Od", "/GS-", "/GR-"])
            .arg(format!("/Fd{}", compiler_pdb.display()))
            .arg(format!("/Fo{}", t.path(&format!("{name}.obj")).display()))
            .arg(cpp));
    };
    compile("mine", "struct Mine { int value; };\nextern \"C\" int entry(){volatile Mine m={42};return m.value;}\n");
    compile("theirs", "struct Theirs { int value; };\nint theirs(){volatile Theirs t={1};return t.value;}\n");
    let pdb = t.path("mine.pdb");
    let mut linker = Command::new(env!("CARGO_BIN_EXE_bald"));
    linker
        .args(["/incremental", "--stats", "--no-fork", "/machine:x64", "/entry:entry", "/subsystem:console"])
        .args(["/nodefaultlib", "/debug:full"])
        .path_arg("/out", &t.path("mine.exe"))
        .path_arg("/pdb", &pdb)
        .arg(t.path("mine.obj"));
    run(&mut linker);
    // Another link's object gains a type, which cl appends to the shared PDB.
    compile(
        "theirs",
        "struct Theirs { int value; };\nstruct Grown { long long wide; };\n\
         int theirs(){volatile Theirs t={1};volatile Grown g={2};return t.value+(int)g.wide;}\n",
    );
    let log = link_log(&mut linker);
    assert!(log.contains("patch-link:") && !log.contains("declined"), "{log}");
    assert_eq!(Command::new(t.path("mine.exe")).status().unwrap().code(), Some(42));
    let text = pdbutil(&["dump", "-types"], &pdb);
    assert!(text.contains("Mine") && !text.contains("<unknown UDT>"), "{text}");
}

/// The bounds GNU ld's script defines win over an input's (libgcc's
/// `_ctors.o` and libmingw32's `pseudo-reloc-list.o` define them), also for
/// that input's own references, and the PDB's publics name the linker's
/// address alone.
#[test]
fn linker_defined_list_bounds_replace_inputs_publics() {
    let Some(t) = P::requiring(&["llvm-pdbutil"], "LLVM PE/PDB tools unavailable") else {
        return;
    };
    let lists = t.cc_target(
        "x86_64-w64-mingw32",
        "lists.c",
        "__attribute__((used)) void *__CTOR_LIST__[2];__attribute__((used)) void *__DTOR_LIST__[2];\
         char __RUNTIME_PSEUDO_RELOC_LIST__, __RUNTIME_PSEUDO_RELOC_LIST_END__;\
         __attribute__((section(\".own\"),used)) void *own[]={&__CTOR_LIST__,&__DTOR_LIST__,\
         &__RUNTIME_PSEUDO_RELOC_LIST__,&__RUNTIME_PSEUDO_RELOC_LIST_END__};",
    );
    let main = t.cc_target(
        "x86_64-w64-mingw32",
        "main.c",
        "extern void *__CTOR_LIST__[],*__DTOR_LIST__[];\
         extern char __RUNTIME_PSEUDO_RELOC_LIST__,__RUNTIME_PSEUDO_RELOC_LIST_END__;\
         __attribute__((section(\".other\"),used)) void *other[]={&__CTOR_LIST__,&__DTOR_LIST__,\
         &__RUNTIME_PSEUDO_RELOC_LIST__,&__RUNTIME_PSEUDO_RELOC_LIST_END__};int mainCRTStartup(void){return 0;}",
    );
    let pdb = t.path("lists.pdb");
    let exe = t.path("lists.exe");
    run(bald("mainCRTStartup", &exe).arg("--pdb").arg(&pdb).arg(&main).arg(&lists));
    let pointers = |name| bald_test_support_pe::pe::pe_section(&exe, name).1[..32].to_vec();
    assert_eq!(pointers(b".own"), pointers(b".other"));
    let publics = run(Command::new("llvm-pdbutil").args(["dump", "-publics"]).arg(&pdb));
    for name in ["__CTOR_LIST__", "__DTOR_LIST__", "__RUNTIME_PSEUDO_RELOC_LIST__", "__RUNTIME_PSEUDO_RELOC_LIST_END__"]
    {
        let quoted = format!("`{name}`");
        assert_eq!(publics.matches(&quoted).count(), 1, "{name}: {publics}");
    }
}

/// lld-link binds a `__buildid` the link knows, here a weak reference
/// (compiler-rt's profile runtime declares one), to the CodeView record's
/// GUID, 4 bytes past its `RSDS` signature.
#[test]
fn build_id_symbol_names_the_codeview_guid() {
    let Some(t) = P::with_tools() else { return };
    let definition = ".globl __buildid\n__buildid: .zero 16\n";
    let selectany = format!(".section .bid,\"dw\",one_only,__buildid\n{definition}");
    for (name, binding) in [("weak", ".weak __buildid\n"), ("strong", definition), ("selectany", &selectany)] {
        let text = format!(".data\n.quad __buildid\n{binding}.text\n.globl entry\nentry: ret\n");
        let object = t.assemble(name, "x86_64-pc-windows-msvc", &text);
        let exe = t.path(&format!("{name}.exe"));
        run(Command::new(bald_test_support_base::bald_executable())
            .args(["-flavor", "link", "--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/build-id"])
            .path_arg("/out", &exe)
            .arg(&object));
        let base = header_field(&exe, "ImageBase");
        let base = u64::from_str_radix(base.trim_start_matches("0x"), 16).unwrap();
        let (_, bytes) = bald_test_support_pe::pe::pe_section(&exe, b".data");
        let pointer = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        assert_ne!(pointer, 0, "{name}: __buildid stayed null");
        let signature = bald_test_support_pe::pe::read_at_rva(&exe, pointer - base - 4, 4);
        assert_eq!(signature, b"RSDS", "{name}");
    }
}
