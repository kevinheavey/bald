//! Incremental links whose edits change sections' permissions,
//! permission variants of `.data`, or PDB global records.

use crate::support::{pdb_publics, read_pdb_publics};
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_lld::Flavor;
use bald_test_support_pe::pe::{P, has, pe_command, tools};
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::process::Command;

fn stderr(t: &AsmLinks, args: &[&str], cache: &OsStr) -> String {
    let output = t.run_cached(&t.bald("lld-link"), args, cache);
    let log = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "{args:?}:\n{log}");
    log
}

/// The characteristics of each section `name` of `out`, sorted.
fn characteristics(t: &AsmLinks, name: &[u8]) -> Vec<u32> {
    let image = bald_test_support_incremental::read_output(t.path("out")).unwrap();
    let u16_at = |at: usize| usize::from(u16::from_le_bytes(image[at..at + 2].try_into().unwrap()));
    let pe = u32::from_le_bytes(image[60..64].try_into().unwrap()) as usize;
    let table = pe + 24 + u16_at(pe + 20);
    let mut found: Vec<u32> = (0..u16_at(pe + 6))
        .map(|index| table + index * 40)
        .filter(|&at| image[at..at + 8].split(|&byte| byte == 0).next() == Some(name))
        .map(|at| u32::from_le_bytes(image[at + 36..at + 40].try_into().unwrap()))
        .collect();
    found.sort();
    found
}

#[test]
fn incremental_edits_keep_the_matching_permission_variant() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let padding = t.obj_for("padding", "x86_64-windows-msvc", &[], ".section .rdata,\"dr\"\n.space 131072\n");
    let cache = t.path("cache").into_os_string();
    for version in 0..3 {
        let (extra, mut add) = if version == 2 {
            (".section .data$extra,\"dws\"\nextra: .long 4\n", "add extra(%rip),%eax\n".to_owned())
        } else {
            ("", String::new())
        };
        if version > 0 {
            add += ".rept 96\nnop\n.endr\n";
        }
        let object = t.obj_for(
            "change.cgu.1234567.rcgu",
            "x86_64-windows-msvc",
            &[],
            &format!(
                ".text\n.globl entry\nentry: mov plain(%rip),%eax\nadd shared(%rip),%eax\nadd writable(%rip),%eax\n{add}ret\n\
                 .section .data$a,\"dw\"\nplain: .long {}\n.section .data$b,\"dws\"\nshared: .long 2\n\
                 .section .text$w,\"dw\"\nwritable: .long 1\n{extra}",
                39 + 10 * version
            ),
        );
        let args = [
            "/incremental",
            "/entry:entry",
            "/subsystem:console",
            "/nodefaultlib",
            "/opt:noref",
            "--stats",
            "/out:out",
            &object,
            &padding,
        ];
        let linked = stderr(&t, &args, &cache);
        if version == 1 {
            assert!(linked.contains("patch-link:"), "{linked}");
        } else if version == 2 {
            assert!(linked.contains("ordered group spans output sections"), "{linked}");
            assert!(linked.contains("incremental patch declined:") && !linked.contains("patch-link:"), "{linked}");
        }
        assert!(stderr(&t, &args, &cache).contains("null-link:"));
        match pe_command(&t.path("out")) {
            Some(mut command) => {
                let expected = 42 + version * 10 + if version == 2 { 4 } else { 0 };
                assert_eq!(command.status().unwrap().code(), Some(expected), "version {version}");
            }
            None => eprintln!("skipping: no PE runner for version {version}"),
        }
        assert_eq!(characteristics(&t, b".data"), [0xc000_0040, 0xd000_0040], "version {version}");
    }
}

/// Two objects' contributions to a section gain and lose a permission, or
/// their contents, one after another. Every relink leaves the sections a link
/// without a cache makes: one with the characteristics of all in GNU ld's
/// way, one for each set of them in LLD's, of which `/merge` moves the first.
#[test]
fn section_permissions_follow_every_contribution() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let mut assembled = BTreeMap::new();
    let mut object = |name: &'static str, permissions: &'static str, version: usize| {
        let path = format!("{name}.o");
        if let Some(bytes) = assembled.get(&(name, permissions, version)) {
            std::fs::write(t.path(&path), bytes).unwrap();
            return path;
        }
        let value = if permissions.starts_with('b') { ".space 4".into() } else { format!(".long {version}") };
        let text = format!(
            ".text\n.globl {name}\n{name}: mov v{name}(%rip),%eax\n.rept {version}\nnop\n.endr\nret\n\
             .section .fuzz,\"{permissions}\"\nv{name}: {value}\n"
        );
        t.obj_for(name, "x86_64-windows-msvc", &[], &text);
        assembled.insert((name, permissions, version), std::fs::read(t.path(&path)).unwrap());
        path
    };
    let entry = t.obj_for("entry", "x86_64-windows-msvc", &[], ".text\n.globl entry\nentry: call one\ncall two\nret\n");
    let gnu = ["-flavor", "ld.bfd", "-m", "i386pep", "--incremental", "-e", "entry", "--subsystem", "console", "-oout"];
    let lld =
        ["-flavor", "lld-link", "/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/out:out"];
    let merge = [&lld[..], &["/merge:.fuzz=.kept"]].concat();
    for (index, style) in [&gnu[..], &lld, &merge].into_iter().enumerate() {
        for (common, other) in [("dw", "dws"), ("dr", "dw"), ("dr", "dx"), ("dw", "bw")] {
            for start in 0..4usize {
                let cache = t.path(&format!("cache{index}{common}{other}{start}"));
                // Each step changes one object's section, in turn, twice over.
                let mut kinds = [start & 1, start >> 1];
                for step in 0..5 {
                    if step > 0 {
                        kinds[step % 2] ^= 1;
                    }
                    let kind = |at: usize| [common, other][kinds[at]];
                    let [one, two] = [object("one", kind(0), step + 1), object("two", kind(1), step + 1)];
                    let args = [style, &[&entry, &one, &two]].concat();
                    let sections = |cache: &OsStr| {
                        let output = t.run_cached(&t.bald(style[1]), &args[2..], cache);
                        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
                        [b".fuzz", b".kept"].map(|name| characteristics(&t, name))
                    };
                    let relinked = sections(cache.as_os_str());
                    let kept = t.path("kept");
                    std::fs::rename(t.path("out"), &kept).unwrap();
                    let fresh = sections(OsStr::new("0"));
                    std::fs::rename(&kept, t.path("out")).unwrap();
                    assert_eq!(
                        relinked, fresh,
                        "{style:?} from {start}, step {step}: {common} and {other} as {kinds:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn incremental_pdbs_keep_one_global_record_per_variable() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-pdbutil"], false) else { return };
    let cache = t.path("pdb.cache").into_os_string();
    let args = [
        "/out:out.exe",
        "/subsystem:console",
        "/entry:mainCRTStartup",
        "/debug",
        "/pdb:out.pdb",
        "/incremental",
        "/opt:noicf",
        "debug.obj",
    ];
    let mut globals = String::new();
    for source in [
        "int globalvar=7; int mainCRTStartup(void) { return globalvar; }",
        "struct Pair { int a, b; }; struct Pair globalvar={9,8}; int mainCRTStartup(void) { return globalvar.a; }",
    ] {
        t.write("debug.c", source);
        t.tool("clang", &["--target=x86_64-windows-msvc", "-g", "-gcodeview", "-c", "debug.c", "-o", "debug.obj"]);
        stderr(&t, &args, &cache);
        assert!(!t.tool("llvm-pdbutil", &["dump", "-symbols", "out.pdb"]).contains("S_GDATA32"));
        globals = t.tool("llvm-pdbutil", &["dump", "-globals", "out.pdb"]);
        assert_eq!(globals.matches("`globalvar`").count(), 1, "{globals}");
    }
    // A plain link by the reference and bald also keeps the record out of
    // the module streams.
    let plain: Vec<&str> = args.iter().copied().filter(|arg| *arg != "/incremental").collect();
    for linker in t.lld_pair(Flavor::LldLink) {
        t.run_ok(&linker, &plain);
        assert!(!t.tool("llvm-pdbutil", &["dump", "-symbols", "out.pdb"]).contains("S_GDATA32"), "{linker:?}");
        let plain_globals = t.tool("llvm-pdbutil", &["dump", "-globals", "out.pdb"]);
        assert!(plain_globals.contains("globalvar"), "{linker:?}: {plain_globals}");
    }
    assert!(globals.contains("Pair"), "{globals}");
}

/// An edit that calls another function of an unchanged object brings its module to the PDB again. The object's variable
/// that nothing uses stays out of the image, and so its record out of the PDB, where it had the address 0000:0000.
#[test]
fn a_patched_pdb_leaves_out_the_variables_that_the_link_collected() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-pdbutil"], false) else { return };
    let cache = t.path("cache").into_os_string();
    let compile = |name: &str, text: &str| {
        t.write(&format!("{name}.c"), text);
        let options =
            ["--target=x86_64-windows-msvc", "-O1", "-g", "-gcodeview", "-ffunction-sections", "-fdata-sections"];
        t.tool("clang", &[&options[..], &["-c", &format!("{name}.c"), "-o", &format!("{name}.obj")]].concat());
    };
    compile(
        "kept",
        "int unused = 7, used = 8;\nint first(void) { return used; }\nint second(int x) { return x * 3; }\n",
    );
    let args = [
        "/incremental",
        "--stats",
        "/entry:entry",
        "/subsystem:console",
        "/nodefaultlib",
        "/debug",
        "/opt:ref",
        "/opt:noicf",
        "edited.obj",
        "kept.obj",
    ];
    for (value, patched) in [("first() + first()", false), ("first() + second(2)", true)] {
        compile("edited", &format!("int first(void), second(int);\nint entry(void) {{ return {value}; }}\n"));
        let log = stderr(&t, &[&args[..], &["/out:out.exe", "/pdb:out.pdb"]].concat(), &cache);
        assert_eq!(log.contains("patch-link:"), patched, "{log}");
        stderr(&t, &[&args[..], &["/out:fresh.exe", "/pdb:fresh.pdb"]].concat(), OsStr::new("0"));
        for pdb in ["fresh.pdb", "out.pdb"] {
            let globals = t.tool("llvm-pdbutil", &["dump", "-globals", pdb]);
            assert!(globals.contains("`used`") && !globals.contains("`unused`"), "{pdb} of {value}: {globals}\n{log}");
        }
    }
}

/// A PDB lists a public for an `/alternatename` alias exactly while some
/// object refers to the alias: an edit that adds the first reference adds
/// the public and one that removes the last reference removes it, as in a
/// fresh link.
#[test]
fn alias_publics_follow_the_references_to_the_alias() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-pdbutil"));
    let target = "x86_64-pc-windows-msvc";
    // Add or remove the references, with a retained or newly typed provider.
    for (referenced_before, edit_provider) in [(false, false), (true, false), (false, true)] {
        let t = P::new();
        let provider = |typed: bool| {
            let kind = if typed { 32 } else { 0 };
            t.cc_target(
                target,
                "a.s",
                &format!(".text\n.globl alt_default\n.def alt_default;.scl 2;.type {kind};.endef\n\
                    .globl plain_default\nplain_default:\nalt_default: lea 5(%rcx), %eax\nret\n\
                    .section .drectve,\"yn\"\n.ascii \" /alternatename:alt_fn=alt_default /alternatename:plain=plain_default\"\n"),
            )
        };
        let user = |referenced: bool| {
            let call = if referenced { "call alt_fn\ncall plain\n" } else { "" };
            t.cc_target(target, "m.s", &format!(".text\n.globl entry\nentry: nop\n{call}ret\n"))
        };
        let link = |fresh: bool| {
            let prefix = if fresh { "fresh" } else { "warm" };
            let output = Command::new(bald_executable())
                .args(["--no-fork", "--stats", "/incremental", "/debug", "/nodefaultlib"])
                .args(["/entry:entry", "/subsystem:console"])
                .arg(format!("/out:{}", t.path(&format!("{prefix}.exe")).display()))
                .arg(t.path("a.obj"))
                .arg(t.path("m.obj"))
                .env("BALD_CACHE", if fresh { "0".into() } else { t.path("warm.cache").into_os_string() })
                .output()
                .unwrap();
            let log = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{log}");
            log
        };
        provider(!edit_provider);
        user(referenced_before);
        link(false);
        if edit_provider {
            provider(true);
        }
        user(!referenced_before);
        let log = link(false);
        assert!(log.contains("patch-link"), "referenced before: {referenced_before}: {log}");
        link(true);
        let [warm, fresh] = pdb_publics(&t);
        // Both targets have the same address. Only the typed one is a function.
        for (name, flags) in [("alt_fn", 2), ("plain", 0)] {
            let expected = (!referenced_before).then_some(flags);
            assert_eq!(fresh.get(name).map(|p| p.1), expected, "{name}: {fresh:?}");
            assert_eq!(warm.get(name).map(|p| p.1), expected, "{name}: {warm:?}");
        }
        assert_eq!(
            warm.keys().collect::<Vec<_>>(),
            fresh.keys().collect::<Vec<_>>(),
            "referenced before: {referenced_before}: {log}"
        );
    }
}

/// The first reference to an alias of a function an earlier patch moved adds
/// a public that names the function's new place, as the function's own does.
#[test]
fn alias_publics_name_a_moved_function() {
    bald_test_support_host_tools::skip_unless!(tools());
    let target = "x86_64-pc-windows-msvc";
    let t = P::new();
    let mut publics = Default::default();
    for (step, (size, call)) in [(4, ""), (200, ""), (200, "call alias\n")].into_iter().enumerate() {
        let provider = format!(
            ".section .text,\"xr\",one_only,body\n.globl body\n.def body;.scl 2;.type 32;.endef\n\
             body:\n.rept {size}\naddl $5, %eax\n.endr\nret\n\
             .section .drectve,\"yn\"\n.ascii \" /alternatename:alias=body\"\n"
        );
        t.cc_target(target, "a.s", &provider);
        t.cc_target(target, "m.s", &format!(".text\n.globl entry\nentry: nop\ncall body\n{call}ret\n"));
        let output = Command::new(bald_executable())
            .args(["--no-fork", "--stats", "/incremental", "/debug", "/nodefaultlib"])
            .args(["/entry:entry", "/subsystem:console"])
            .arg(format!("/out:{}", t.path("warm.exe").display()))
            .args([t.path("a.obj"), t.path("m.obj")])
            .env("BALD_CACHE", t.path("warm.cache"))
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        assert_eq!(log.contains("patch-link"), step != 0, "step {step}: {log}");
        publics = read_pdb_publics(&t.path("warm.pdb"), &t.path("warm.exe"));
    }
    assert_eq!(publics["alias"].1, 2, "{publics:?}");
    assert_eq!(publics["alias"], publics["body"], "{publics:?}");
}

/// LLD leaves out a section flagged as a comment (`IMAGE_SCN_LNK_INFO`)
/// and refuses references to it. The patch linked it as any other.
#[test]
fn a_section_that_becomes_a_comment_is_left_out() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let cache = t.path("cache").into_os_string();
    for (version, flags, links) in [(0, "dw", true), (1, "dwi", false), (2, "dw", true)] {
        let object = t.obj_for(
            "change",
            "x86_64-windows-msvc",
            &[],
            &format!(
                ".text\n.globl entry\nentry: mov plain(%rip),%eax\nret\n.section .data$a,\"{flags}\"\nplain: .long 1\n"
            ),
        );
        let args =
            ["/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/opt:noref", "--stats", &object];
        for (cache, out) in [(cache.as_os_str(), "/out:out"), (OsStr::new("0"), "/out:fresh")] {
            let output = t.run_cached(&t.bald("lld-link"), &[&args[..], &[out]].concat(), cache);
            let log = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.success(), links, "{version}: {log}");
            assert!(links || log.contains("in a discarded section"), "{version}: {log}");
        }
    }
}
