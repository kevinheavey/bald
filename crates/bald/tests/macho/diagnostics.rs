use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::image::macho_sections;
use bald_test_support_macho::macho::{
    ARM64, Md, Sdk, assert_success, exit_code, have_arm64_clang, have_tools, llvm_tool, nm, nm_with,
};
use std::path::{Path, PathBuf};
use std::process::Command;

/// `-demangle` changes C++ spellings in diagnostics, not the stored names.
/// Undefined references are reported while applying relocations, duplicates
/// during symbol resolution (including under `-r`).
#[test]
fn demangle_renders_cpp_symbols_in_diagnostics() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let missing = t.cc("missing.cpp", "int missing(int);\nint main(){ return missing(42); }\n");

    let (_, raw) = t.link_to("missing-raw.out", &[&missing], &["-static", "-e", "_main"]);
    assert!(!raw.status.success(), "an undefined C++ symbol linked");
    let raw = String::from_utf8_lossy(&raw.stderr);
    assert!(
        raw.contains("__Z7missingi") && !raw.contains("missing(int)"),
        "raw diagnostic did not retain the Mach-O symbol spelling:\n{raw}"
    );

    let (_, readable) = t.link_to("missing-readable.out", &[&missing], &["-demangle", "-static", "-e", "_main"]);
    assert!(!readable.status.success(), "an undefined C++ symbol linked");
    let readable = String::from_utf8_lossy(&readable.stderr);
    assert!(
        readable.contains("missing(int)") && !readable.contains("__Z7missingi"),
        "-demangle did not render the undefined C++ symbol:\n{readable}"
    );

    let a = t.cc("duplicate-a.cpp", "int duplicate(int x){ return x + 1; }\n");
    let b = t.cc("duplicate-b.cpp", "int duplicate(int x){ return x + 2; }\n");
    for (label, extra) in
        [("final", &["-demangle", "-static", "-e", "_main"][..]), ("partial", &["-r", "-demangle"][..])]
    {
        let (_, output) = t.link_to(&format!("duplicate-{label}.out"), &[&a, &b], extra);
        assert!(!output.status.success(), "{label} link accepted duplicates");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            error.contains("duplicate(int)") && !error.contains("__Z9duplicatei"),
            "{label} link did not demangle its duplicate diagnostic:\n{error}"
        );
    }
}

/// The debug map names the source (DWARF 5 records it as `DW_FORM_strx*`)
/// and an absolute object path, so dsymutil works from any directory.
#[test]
fn debug_map_names_the_source_and_an_absolute_object_path() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let obj = t.path("srcname.o");
    write_fixture(
        t.path("srcname.c"),
        "int srcname_fn(int x){ return x + 1; }\nint main(void){ return srcname_fn(6); }\n",
    );
    // -gdwarf-5 for DW_FORM_strx, and a relative input path so DW_AT_name is
    // the bare file name and only DW_AT_comp_dir says where it lives.
    Command::new("clang")
        .args(["-target", ARM64, "-gdwarf-5", "-O0", "-c", "srcname.c", "-o", "srcname.o"])
        .current_dir(t.dir.path())
        .checked_output();
    let abbrev = llvm_tool("llvm-dwarfdump").arg("--debug-abbrev").arg(&obj).output().unwrap();
    let abbrev = String::from_utf8_lossy(&abbrev.stdout);
    assert!(
        abbrev.lines().any(|l| l.contains("DW_AT_name") && l.contains("DW_FORM_strx")),
        "this clang emits no DW_FORM_strx for DW_AT_name, so the case under test \
         is not present:\n{abbrev}"
    );

    for (what, args) in [("-r", vec!["-r"]), ("executable", sdk.libs().to_vec())] {
        // Run from the temp directory naming the object relatively, as a
        // build system does; an absolute argument would pass trivially.
        let name = format!("dm_{}.out", what.trim_start_matches('-'));
        bald_test_support_macho::macho::link_command()
            .args(["-o", &name])
            .args(&args)
            .arg("srcname.o")
            .current_dir(t.dir.path())
            .checked_as(&format!("bald {what}"));
        let text = nm_with(&["-a", "-p"], &t.path(&name));
        assert!(
            text.lines().any(|l| l.contains(" SO ") && l.trim_end().ends_with("srcname.c")),
            "{what}: debug map names no source file (DW_FORM_strx unresolved?):\n{text}"
        );
        let oso = text
            .lines()
            .find(|l| l.contains("OSO "))
            .and_then(|l| l.split("OSO ").nth(1))
            .unwrap_or("")
            .trim()
            .to_string();
        assert!(
            oso.starts_with('/') && oso.ends_with("srcname.o"),
            "{what}: N_OSO is {oso:?}, which will not resolve from another directory"
        );
    }

    // dsymutil, run from elsewhere, follows the map back to the object.
    let (partial, _) = t.link_to("dm_r_again", &[&obj], &["-r"]);
    let exe = t.path("dm_exe");
    assert!(Command::new("clang").arg(&partial).arg("-o").arg(&exe).status().unwrap().success());
    let dsym = t.path("elsewhere.dSYM");
    let ds = Command::new("dsymutil").input_output(&exe, &dsym).current_dir("/").checked_output();
    let dwarf = dsym.join("Contents/Resources/DWARF").join(exe.file_name().unwrap());
    let dump = llvm_tool("llvm-dwarfdump").arg("--debug-info").arg(&dwarf).output().unwrap();
    assert!(
        String::from_utf8_lossy(&dump.stdout).contains("srcname.c"),
        "dsymutil run from / could not follow the debug map back to the object; \
         stderr: {}",
        String::from_utf8_lossy(&ds.stderr)
    );
}

/// The map gives each section the size its header does. An incremental link
/// reserves growth room at the end of its sections; that tail is not part
/// of the section, and the map once listed it as if it were.
#[test]
fn map_section_sizes_match_the_headers_of_an_incremental_link() {
    let Some(t) = Md::with_tools() else { return };
    let sdk = Sdk::or_stand_in();
    let o = t.cc("grow.c", "int helper(int x){ return x*3; }\nint main(void){ return helper(2); }\n");
    let map = t.path("grow.map");
    let exe = t.link_to_ok("grow.out", &[&o], &sdk.with(&["--incremental", "-map", map.to_str().unwrap()]));
    let text = std::fs::read_to_string(&map).expect("-map wrote no file");
    let (_, headers) = macho_sections(&std::fs::read(&exe).unwrap());
    let rows = text.split("# Sections:").nth(1).unwrap().split("# Symbols:").next().unwrap();
    let mut checked = 0;
    for row in rows.lines().filter(|row| row.starts_with("0x")) {
        let fields: Vec<_> = row.split('\t').collect();
        let size = u64::from_str_radix(fields[1].trim_start_matches("0x"), 16).unwrap();
        let header = headers.iter().find(|header| header.segment == fields[2] && header.name == fields[3]);
        let header = header.unwrap_or_else(|| panic!("{row}: no such section header"));
        assert_eq!(size, header.size, "{row}");
        checked += 1;
    }
    assert!(checked >= 2, "{text}");
}

/// `-map`, `-S` and `-t` do what ld64 does with them.
#[test]
fn map_init_strip_and_trace_are_honoured() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let o = t.cc("flags.c", "int fl_helper(int x){ return x*3; }\nint main(void){ return fl_helper(2)+1; }\n");

    // -map: a link map naming the inputs, sections and symbol sizes.
    let map = t.path("out.map");
    t.link_ok(&[&o], &sdk.with(&["-map", map.to_str().unwrap()]));
    let text = std::fs::read_to_string(&map).expect("-map wrote no file");
    for want in ["# Object files:", "# Sections:", "# Symbols:", "__TEXT\t__text"] {
        assert!(text.contains(want), "map is missing {want:?}:\n{text}");
    }
    let helper =
        text.lines().find(|l| l.ends_with("_fl_helper")).unwrap_or_else(|| panic!("no _fl_helper in the map:\n{text}"));
    let size = helper.split('\t').nth(1).unwrap_or("0x0");
    assert_ne!(size.trim(), "0x00000000", "map gives _fl_helper zero size:\n{text}");

    // -S: no debug map, and the image still runs.
    let dbg_o =
        t.cc_with("flagsg.c", "int g_fn(int x){ return x+1; }\nint main(void){ return g_fn(5); }\n", &["-g", "-O0"]);
    let stabs = |p: &Path| nm_with(&["-a", "-p"], p).lines().filter(|l| l.contains(" - ")).count();
    let plain = t.link_to_ok("dbg_plain", &[&dbg_o], &sdk.libs());
    assert!(stabs(&plain) > 0, "the -g link carries no debug map, so -S proves nothing");
    let stripped = t.link_to_ok("dbg_stripped", &[&dbg_o], &sdk.with(&["-S"]));
    assert_eq!(stabs(&stripped), 0, "-S left the debug map in place");
    assert_eq!(exit_code(&stripped), Some(6), "-S broke the image");

    // -t: name each input as it is read.
    let (_, out) = t.link(&[&o], &sdk.with(&["-t"]));
    assert_success(&out, "bald -t");
    let listed = String::from_utf8_lossy(&out.stdout);
    assert!(listed.contains("flags.o"), "-t named no input files: {listed:?}");
}

/// `-init` names a function dyld runs when the image loads; checked by
/// loading it.
#[test]
fn init_flag_runs_the_named_function_at_load() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let lib =
        t.cc("initlib.c", "static int ran = 0;\nvoid my_init(void){ ran = 1; }\nint get_ran(void){ return ran; }\n");
    let dylib = t.link_to_ok("libinit.dylib", &[&lib], &sdk.with(&["-dylib", "-init", "_my_init"]));

    // dlopen it and ask whether the initialiser ran.
    let host = t.host_exe(
        "inithost.c",
        "#include <dlfcn.h>\n#include <stdio.h>\n\
         int main(int c, char**v){ void *h = dlopen(v[1], RTLD_NOW);\n\
           if(!h){ fprintf(stderr, \"dlopen: %s\\n\", dlerror()); return 2; }\n\
           int (*g)(void) = (int(*)(void))dlsym(h, \"get_ran\");\n\
           return g ? g() : 3; }\n",
        &[],
    );
    let run = Command::new(&host).arg(&dylib).output().unwrap();
    assert_eq!(
        run.status.code(),
        Some(1),
        "the -init function did not run at load (2 = dlopen failed, 3 = no get_ran, \
         0 = loaded but the initialiser never fired): {}",
        String::from_utf8_lossy(&run.stderr)
    );

    // A name nothing defines is a command-line mistake, as in ld64.
    let (_, out) = t.link_to("bad.dylib", &[&lib], &sdk.with(&["-dylib", "-init", "_nope"]));
    assert!(!out.status.success(), "-init accepted an undefined symbol");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("_nope"),
        "unhelpful error: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// `-init` is a liveness root for `-dead_strip`, and pulls its definition
/// out of an archive. (`-init` is only valid for a dylib, as in ld64.)
#[test]
fn dead_strip_keeps_the_init_function() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let init_object = t.cc("dead_init.c", "extern int ran;\nvoid dead_init(void){ ran = 40; }\n");
    let main_object = t.cc("dead_main.c", "int ran = 0;\nint get_ran(void){ return ran + 2; }\n");
    let archive = t.archive("libdeadinit.a", &[&init_object]);
    let dylib = t.link_to_ok(
        "libdeadinit.dylib",
        &[&main_object, &archive],
        &sdk.with(&["-dylib", "-dead_strip", "-init", "_dead_init"]),
    );
    let host = t.host_exe(
        "deadinithost.c",
        "#include <dlfcn.h>\n\
         int main(int c, char**v){ void *h = dlopen(v[1], RTLD_NOW); if(!h) return 1;\n\
           int (*g)(void) = (int(*)(void))dlsym(h, \"get_ran\"); return g ? g() : 3; }\n",
        &[],
    );
    let run = Command::new(&host).arg(&dylib).output().unwrap();
    assert_eq!(run.status.code(), Some(42), "-dead_strip removed or failed to run the -init function");
}

/// `-why_load` names the symbol that pulled each archive member in,
/// including members pulled by other members.
#[test]
fn why_load_names_the_symbol_that_pulled_each_member() {
    let Some(t) = Md::with_tools() else { return };
    // main wants _mid, whose member wants _deep; nothing wants _idle.
    let deep = t.cc("wl_deep.c", "int wl_deep(void){ return 9; }\n");
    let mid = t.cc("wl_mid.c", "int wl_deep(void);\nint wl_mid(void){ return wl_deep(); }\n");
    let idle = t.cc("wl_idle.c", "int wl_idle(void){ return 0; }\n");
    let main_o = t.cc("wl_main.c", "int wl_mid(void);\nint main(void){ return wl_mid(); }\n");
    let archive = t.archive("libwl.a", &[&deep, &mid, &idle]);

    let (_, out) = t.link(&[&main_o, &archive], &["-why_load", "-r"]);
    assert_success(&out, "bald -why_load");
    let text = String::from_utf8_lossy(&out.stdout);

    assert!(
        text.contains("_wl_mid forced load of") && text.contains("wl_mid.o"),
        "-why_load did not report the member main needed:\n{text}"
    );
    assert!(
        text.contains("_wl_deep forced load of") && text.contains("wl_deep.o"),
        "-why_load did not report the member pulled in by another member:\n{text}"
    );
    assert!(!text.contains("wl_idle.o"), "-why_load reported a member that nothing pulled in:\n{text}");
}

/// A reference an eager object already satisfies must not pull a
/// conflicting definition out of an archive.
#[test]
fn eager_definition_prevents_archive_duplicate_from_being_pulled() {
    let Some(t) = Md::with_tools() else { return };
    let main_o = t.cc("ed_main.c", "int ed_choice(void); int main(void){ return ed_choice(); }\n");
    let eager = t.cc("ed_eager.c", "int ed_choice(void){ return 1; }\n");
    let duplicate = t.cc("ed_duplicate.c", "int ed_choice(void){ return 2; }\n");
    let archive = t.archive("libed.a", &[&duplicate]);

    let (_, out) = t.link(&[&main_o, &eager, &archive], &["-why_load", "-r"]);
    assert_success(&out, "bald pulled a duplicate definition");
    assert!(
        !String::from_utf8_lossy(&out.stdout).contains("ed_duplicate.o"),
        "-why_load reports an archive member whose symbol was already defined"
    );
}

/// `main` in a static library is a root even though no relocation names it,
/// as with gtest_main.
#[test]
fn entry_symbol_pulls_its_archive_member() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let m = t.cc("em_main.c", "int em_worker(void);\nint main(void){ return em_worker(); }\n");
    let w = t.cc("em_worker.c", "int em_worker(void){ return 42; }\n");
    let archive = t.archive("libem.a", &[&m]);
    assert!(!nm(&w).contains("_main"), "the object must not reference _main, or this proves nothing");

    let exe = t.link_ok(&[&w, &archive], &sdk.libs());
    assert_eq!(exit_code(&exe), Some(42));
}

/// A rebased pointer keeps a tag in its top byte (chained fixups store it in
/// `high8`); libc++ marks non-unique type names this way.
#[test]
fn chained_rebase_keeps_a_tag_in_the_top_byte() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    // C rejects this initializer, so it is written in assembly.
    let asm = t.cc(
        "tagged.S",
        ".section __DATA,__data\n.globl _tagged\n.p2align 3\n_tagged:\n\
         \t.quad _target_obj + 0x8000000000000000\n",
    );
    let c = t.cc(
        "tagmain.c",
        "#include <stdint.h>\n\
         int target_obj = 7;\n\
         extern uintptr_t tagged;\n\
         int main(void){\n\
           if ((tagged >> 56) != 0x80) return 1;\n\
           if ((int*)(tagged & 0x00FFFFFFFFFFFFFFULL) != &target_obj) return 2;\n\
           return 42; }\n",
    );
    let exe = t.link_ok(&[&c, &asm], &sdk.libs());
    assert_eq!(exit_code(&exe), Some(42), "chained rebase lost the tag (1) or the address (2)");
    // And the classic opcode encoding.
    let exe = t.link_to_ok("tag_nc", &[&c, &asm], &sdk.with(&["-no_fixup_chains"]));
    assert_eq!(exit_code(&exe), Some(42));
}

/// An error about the output names the output file.
#[test]
fn output_errors_name_the_file() {
    let Some(t) = Md::with_tools() else { return };
    let o = t.cc("oe.c", "int main(void){ return 0; }\n");
    let missing = t.path("no/such/dir/prog");
    // Static, so a host without the SDK's libSystem reaches the output too.
    let out = bald_test_support_macho::macho::link_command()
        .args(["-static", "-e", "_main", "-o"])
        .arg(&missing)
        .arg(&o)
        .output()
        .unwrap();
    assert!(!out.status.success(), "linking into a missing directory should fail");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("no/such/dir/prog"), "the error does not name the file it could not create: {err}");
    assert!(
        err.contains("output file"),
        "the error does not say it is about the OUTPUT, so it reads like a \
         missing input: {err}"
    );
}

/// ld64's `-map FILE` and `-demangle` are not lld-link's `/MAP` and
/// `/DEMANGLE`, whatever the PE front end takes with a dash: together they
/// write the Mach-O map and render C++ names in diagnostics.
#[test]
fn ld64_map_and_demangle_reach_the_macho_link() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let program = t.cc("mapped.cpp", "int helper(int x){ return x + 1; }\nint main(){ return helper(41); }\n");
    let map = t.path("mapped.map");
    let map_arg = map.display().to_string();
    let (_, output) = t.link_to("mapped.out", &[&program], &["-map", &map_arg, "-demangle", "-static", "-e", "_main"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let text = std::fs::read_to_string(&map).expect("-map wrote no map");
    assert!(text.contains("# Path:"), "not a Mach-O map:\n{text}");

    let missing = t.cc("missing-mapped.cpp", "int missing(int);\nint main(){ return missing(42); }\n");
    let (_, output) =
        t.link_to("missing-mapped.out", &[&missing], &["-map", &map_arg, "-demangle", "-static", "-e", "_main"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "an undefined C++ symbol linked");
    assert!(
        error.contains("missing(int)") && !error.contains("cannot read input"),
        "-map/-demangle did not reach the Mach-O link:\n{error}"
    );
}

/// A load or store's PAGEOFF12 immediate counts access units, so a target
/// between units cannot be encoded: an error, as in lld, not a truncation.
#[test]
fn misaligned_scaled_pageoff12_is_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let source = |addend: u32| {
        format!(
            ".section __TEXT,__text,regular,pure_instructions\n\
             .globl _main\n_main:\n adrp x1, _v@PAGE\n\
             ldr x0, [x1, _v@PAGEOFF+{addend}]\n ret\n\
             .section __DATA,__data\n.p2align 3\n.globl _v\n_v: .quad 1, 2\n\
             .subsections_via_symbols\n"
        )
    };
    let aligned = t.cc("aligned.s", &source(8));
    t.link_to_ok("aligned.out", &[&aligned], &["-static", "-e", "_main"]);
    let misaligned = t.cc("misaligned.s", &source(3));
    let (_, output) = t.link_to("misaligned.out", &[&misaligned], &["-static", "-e", "_main"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && error.contains("is not 8-byte aligned"),
        "a misaligned 64-bit PAGEOFF12 load linked:\n{error}"
    );
}

/// A chained rebase holds a 36-bit image offset and a top-byte tag; a
/// pointer below the image or beyond 64 GiB of it does not fit, and was
/// truncated.
#[test]
fn chained_rebase_target_out_of_range_is_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    for (name, pointer) in [("below", "_f - 0x200000000"), ("beyond", "_f + 0x1000000000")] {
        let o = t.cc(
            &format!("{name}.s"),
            &format!(
                ".section __TEXT,__text,regular,pure_instructions\n\
                 .globl _f\n_f: ret\n.section __DATA,__data\n.quad {pointer}\n"
            ),
        );
        let (_, output) =
            t.link_to(&format!("lib{name}.dylib"), &[&o], &["-dylib", "-platform_version", "macos", "13", "13"]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && error.contains("does not fit"),
            "{name}: an out-of-range chained rebase linked:\n{error}"
        );
    }
}

/// Classic rebase and bind opcodes name a segment in a 4-bit immediate: a
/// pointer in the seventeenth segment or later cannot be described, and
/// OR-ing its index in corrupted the opcode. Chained fixups have no such
/// limit.
#[test]
fn classic_fixups_beyond_segment_fifteen_are_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let mut source = String::from(".section __TEXT,__text,regular,pure_instructions\n.globl _f\n_f: ret\n");
    for segment in 1..=16 {
        source.push_str(&format!(".section __SEG{segment},__d\n.quad _f\n"));
    }
    let o = t.cc("segments.s", &source);
    let classic = ["-dylib", "-platform_version", "macos", "11", "11"];
    let (_, output) = t.link_to("libclassic.dylib", &[&o], &classic);
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && error.contains("segments 0 to 15"),
        "a rebase in segment 16 linked with classic opcodes:\n{error}"
    );
    t.link_to_ok("libchained.dylib", &[&o], &["-dylib", "-platform_version", "macos", "13", "13"]);
}

/// x86-64 names a `.cfi_personality` label that has no symbol by section
/// in a GOT relocation, whose field does not say where in the section it
/// points. lld rejects it; resolving it directly put the personality
/// function, not a pointer to it, where the unwinder reads a pointer.
#[test]
fn section_based_got_relocation_is_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let o = t.cc_for(
        "x86_64-apple-macos11",
        "personality.s",
        ".section __TEXT,__text,regular,pure_instructions\n\
         Lpersonality: retq\n\
         .globl _f\n_f:\n .cfi_startproc\n .cfi_personality 155, Lpersonality\n\
         pushq %rbp\n .cfi_def_cfa_offset 16\n .cfi_offset %rbp, -16\n\
         movq %rsp, %rbp\n .cfi_def_cfa_register %rbp\n\
         .cfi_escape 0x10, 0x03, 0x01, 0x30\n popq %rbp\n retq\n .cfi_endproc\n\
         .subsections_via_symbols\n",
    );
    let (_, output) = t.link_to("personality.out", &[&o], &["-static", "-e", "_f", "-arch", "x86_64"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && error.contains("GOT relocation must be extern"),
        "a section-based GOT relocation linked:\n{error}"
    );
}

/// A section-based relocation into `__cstring` must point inside it: with
/// the section's address moved past the string, ld64.lld refuses the
/// object, where resolving it wrapped to an address before the section.
/// x86-64 names a local label's section, both from a pointer and from
/// `leaq`.
#[test]
fn section_based_literal_relocation_outside_the_section_is_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    for (kind, code, data) in
        [("unsigned", "retq", "_p: .quad L_str"), ("signed", "leaq L_str(%rip), %rax\n retq", "_p: .quad 0")]
    {
        let o = t.cc_for(
            "x86_64-apple-macos11",
            &format!("cs-{kind}.s"),
            &format!(
                ".section __TEXT,__text\n.globl _main\n_main: {code}\n\
                 .section __TEXT,__cstring,cstring_literals\n.asciz \"pad\"\n\
                 L_str: .asciz \"hi\"\n.data\n.globl _p\n{data}\n"
            ),
        );
        let flags = ["-static", "-e", "_main", "-arch", "x86_64"];
        t.link_to_ok(&format!("cs-{kind}.out"), &[&o], &flags);
        // section_64: the address follows the two 16-byte names.
        let mut bytes = std::fs::read(&o).unwrap();
        let header = (bytes.windows(10)).position(|name| name == b"__cstring\0").expect("no __cstring header");
        let addr = u64::from_le_bytes(bytes[header + 32..header + 40].try_into().unwrap());
        bytes[header + 32..header + 40].copy_from_slice(&(addr + 0x100).to_le_bytes());
        let bad = write_fixture(t.path(&format!("cs-bad-{kind}.o")), bytes);
        let (_, output) = t.link_to(&format!("cs-bad-{kind}.out"), &[&bad], &flags);
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && error.contains("(__cstring): offset is outside the section"),
            "{kind}: a relocation before __cstring linked:\n{error}"
        );
    }
}

/// The `to` end of a SUBTRACTOR pair names `__cstring` by section, the field
/// holding its in-object address: one past the section's end, or before
/// it, names no string, and is refused as for a lone relocation. The end
/// itself names the last string's end, as ld64 allows (LLD #139439). arm64 has the same pair, so the x86-64 object is retargeted
/// (its SUBTRACTOR type renumbered) to cover that path too.
#[test]
fn subtractor_pair_literal_target_outside_the_section_is_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let o = t.cc_for(
        "x86_64-apple-macos11",
        "cs-sub.s",
        ".section __TEXT,__text\n.globl _main\n_main: retq\n\
         .section __TEXT,__cstring,cstring_literals\n.asciz \"pad\"\n\
         L_str: .asciz \"hi\"\n.data\n_p: .quad L_str - _p\n",
    );
    let original = std::fs::read(&o).unwrap();
    let word = |bytes: &[u8], at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    // section_64: the offset and the relocations follow the two names,
    // address, size and alignment.
    let header = (original.windows(7)).position(|name| name == b"__data\0").expect("no __data header");
    let field = word(&original, header + 48) as usize;
    let (relocs, count) = (word(&original, header + 56) as usize, word(&original, header + 60));
    // __cstring follows the one-byte retq: "pad" at 1, L_str at 5, size 7.
    for (arch, cpu) in [("x86_64", None), ("arm64", Some(0x0100_000c_u32))] {
        for (delta, ok) in [(0, true), (2, true), (-4, true), (3, true), (4, false), (100, false), (-5, false)] {
            let mut bytes = original.clone();
            let value = i64::from_le_bytes(bytes[field..field + 8].try_into().unwrap()) + delta;
            bytes[field..field + 8].copy_from_slice(&value.to_le_bytes());
            if let Some(cpu) = cpu {
                bytes[4..12].copy_from_slice(&[cpu.to_le_bytes(), [0; 4]].concat());
                for k in 0..count as usize {
                    let at = relocs + 8 * k + 4;
                    let info = word(&bytes, at);
                    // X86_64_RELOC_SUBTRACTOR (5) is ARM64_RELOC_SUBTRACTOR (1).
                    if info >> 28 == 5 {
                        bytes[at..at + 4].copy_from_slice(&(info & 0x0fff_ffff | 1 << 28).to_le_bytes());
                    }
                }
            }
            let name = format!("cs-sub-{arch}-{delta}");
            let input = write_fixture(t.path(&format!("{name}.o")), bytes);
            let flags = ["-static", "-e", "_main", "-arch", arch];
            let (_, output) = t.link_to(&format!("{name}.out"), &[&input], &flags);
            let error = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.success(), ok, "{arch} {delta}:\n{error}");
            assert!(ok || error.contains("(__cstring): offset is outside the section"), "{error}");
        }
    }
}

/// A 4-byte absolute field holds unsigned addresses through 4 GiB minus 1.
/// On arm64 it can also hold signed constants produced by a negative addend.
#[test]
fn absolute_32_bit_field_out_of_range_is_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    // The absolute symbols are defined apart, or the assembler folds them.
    let far = |arch: &str, target: &str| {
        t.cc_for(
            target,
            &format!("far-{arch}.s"),
            ".globl _abs, _max, _far\n_abs = 0x1234\n_max = 0xffffffff\n_far = 0x100000040\n",
        )
    };
    let source = |main: &str, field: &str| {
        format!(
            ".section __TEXT,__text,regular,pure_instructions\n\
             .globl _main\n_main: {main}\n\
             .section __DATA,__data\n.globl _q\n_q: .long {field}\n\
             .subsections_via_symbols\n"
        )
    };
    let fits = t.cc("fits.s", &source("ret", "_abs - 0x2000, _max - 0x7fffffff, _max"));
    let out = t.link_to_ok("fits.out", &[&fits, &far("arm64", ARM64)], &["-static", "-e", "_main"]);
    let image = std::fs::read(&out).unwrap();
    let q = bald_test_support_macho::image::section(&image, "__data").expect("no __data");
    assert_eq!(
        &image[q.file_offset as usize..][..12],
        [((0x1234i32 - 0x2000) as u32), 0x80000000, 0xffffffff].map(u32::to_le_bytes).concat(),
    );
    for (index, (arch, target, main, field)) in [
        ("arm64", ARM64, "ret", "_far"),
        ("arm64", ARM64, "ret", "_max + 1"),
        ("arm64", ARM64, "ret", "_main"),
        ("x86_64", "x86_64-apple-macos11", "retq", "_main"),
        ("x86_64", "x86_64-apple-macos11", "retq", "_far"),
    ]
    .into_iter()
    .enumerate()
    {
        let o = t.cc_for(target, &format!("{arch}-{index}.s"), &source(main, field));
        let far = far(arch, target);
        let (_, output) =
            t.link_to(&format!("{arch}-{index}.out"), &[&o, &far], &["-static", "-e", "_main", "-arch", arch]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && error.contains("is out of range"),
            "{arch}: .long {field} linked:\n{error}"
        );
    }
}

/// Executables have a nonzero image base: a positive address below it must
/// not be clamped to offset zero and rewritten as a pointer to the header.
#[test]
fn executable_chained_rebases_below_the_image_base_are_rejected() {
    skip_unless!(have_tools());
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        for bias in ["0x80000000", "0x100000000"] {
            let object = t.cc_for(
                &format!("{arch}-apple-macos13"),
                "below.s",
                &format!(
                    ".section __TEXT,__text,regular,pure_instructions\n\
                     .globl _main\n_main: ret\n\
                     .section __DATA,__data\n.p2align 3\n.quad _main - {bias}\n"
                ),
            );
            let flags = sdk.with(&["-arch", arch, "-platform_version", "macos", "13", "13", "-fixup_chains"]);
            let path = write_fixture(t.path("below.out"), b"existing output");
            let (_, output) = t.link_to("below.out", &[&object], &flags);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success() && stderr.contains("does not fit"), "{arch}: {bias}: {stderr}");
            assert_eq!(std::fs::read(path).unwrap(), b"existing output");
            // Classic rebases retain the actual pointer and can represent it.
            let classic = sdk.with(&["-arch", arch, "-platform_version", "macos", "13", "13", "-no_fixup_chains"]);
            t.link_to_ok("classic.out", &[&object], &classic);
        }
    }
}

/// A thread-local neither defined nor imported is undefined, as in ld64 and
/// ld64.lld: its `__thread_ptrs` slot would stay null.
#[test]
fn undefined_thread_local_is_an_error() {
    let Some(t) = Md::with_tools() else { return };
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    for arch in ["arm64", "x86_64"] {
        let object = t.cc_for(
            &format!("{arch}-apple-macos13"),
            &format!("tlv-{arch}.c"),
            "extern __thread int x;\nint main(void){ return x; }\n",
        );
        let flags = sdk.with(&["-arch", arch, "-platform_version", "macos", "13", "13"]);
        let (_, output) = t.link_to("tlv.out", &[&object], &flags);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && stderr.contains("undefined symbol: _x\n>>> referenced by "),
            "{arch}: {stderr}"
        );
        // A name the link may leave to dyld is bound instead.
        let mut lookup = flags.clone();
        lookup.extend(["-U", "_x"]);
        t.link_to_ok("tlv-lookup.out", &[&object], &lookup);
    }
}

/// A compact-unwind personality neither defined nor imported is undefined,
/// as in ld64 and ld64.lld; dropping it leaves the LSDA without its routine.
#[test]
fn undefined_compact_unwind_personality_is_an_error() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let sdk = bald_test_support_macho::macho::Sdk::stand_in();
    let object = t.cxx_with(
        "personality.cpp",
        "struct D { ~D(); };\nvoid g();\n\
         int f() { D d; try { g(); } catch (int) { return 1; } return 0; }\n",
        &["-O0"],
    );
    let mut flags = sdk.with(&["-dylib", "-platform_version", "macos", "13", "13"]);
    for name in ["__Z1gv", "__ZN1DD1Ev", "___cxa_begin_catch", "___cxa_end_catch", "__Unwind_Resume", "__ZTIi"] {
        flags.extend(["-U", name]);
    }
    let (_, output) = t.link_to("personality.dylib", &[&object], &flags);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("undefined symbol: ___gxx_personality_v0"), "{stderr}");
    flags.extend(["-U", "___gxx_personality_v0"]);
    t.link_to_ok("personality-lookup.dylib", &[&object], &flags);
}

/// ld64.lld warns "Error writing dependency info to file" and still links
/// when `-dependency_info` names a file it cannot create (LLD 23).
#[test]
fn an_unwritable_dependency_info_is_a_warning() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let program = t.cc("main.c", "int main(void){ return 0; }\n");
    let ledger = t.path("missing-dir/deps");
    let ledger = ledger.display().to_string();
    let (out, output) = t.link_to("deps.out", &[&program], &["-dependency_info", &ledger, "-static", "-e", "_main"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    assert!(String::from_utf8_lossy(&output.stderr).contains("warning: cannot write -dependency_info"));
    assert!(out.exists());
}

/// ld64.lld's `--print-symbol-order` lists, in the order the call-graph
/// profile placed them, the symbols of each profiled atom; LLD 23 prints
/// exactly these lines for these inputs. A path it cannot create fails
/// the link, and without a profile sort it writes nothing.
#[test]
fn print_symbol_order_lists_the_profiled_order() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let first = t.cc(
        "first.s",
        "\t.text\n\t.globl _main\n_main: ret\n\t.globl _a\n_a: ret\n\t.globl _b\n_b: ret\n_local_c: ret\n\
         \t.cg_profile _a, _b, 100\n\t.cg_profile _b, _local_c, 50\n\t.cg_profile _main, _a, 30\n\
         \t.subsections_via_symbols\n",
    );
    let second = t.cc(
        "second.s",
        "\t.text\n\t.globl _x\n_x: ret\n\t.globl _y\n_y: ret\n\t.space 64\n\t.globl _z\n_z: ret\n\
         \t.cg_profile _x, _a, 500\n\t.cg_profile _z, _y, 70\n\t.cg_profile _main, _z, 90\n\
         \t.subsections_via_symbols\n",
    );
    let order = t.path("order.txt");
    let flag = format!("--print-symbol-order={}", order.display());
    let (_, output) = t.link_to("ordered.out", &[&first, &second], &[&flag, "-e", "_main", "-static"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let text = std::fs::read_to_string(&order).unwrap();
    assert_eq!(
        text.split_whitespace().collect::<Vec<_>>(),
        ["ltmp0", "_x", "_a", "_b", "_local_c", "ltmp0", "_main", "_z", "_y"]
    );

    let unsorted = t.path("unsorted.txt");
    let flag = format!("--print-symbol-order={}", unsorted.display());
    let (_, output) = t.link_to(
        "unsorted.out",
        &[&first, &second],
        &[&flag, "--no-call-graph-profile-sort", "-e", "_main", "-static"],
    );
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    assert!(!unsorted.exists());

    // An empty name asks for nothing, as in LLD.
    let (_, output) = t.link_to("empty.out", &[&first], &["--print-symbol-order=", "-e", "_main", "-static"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));

    let flag = format!("--print-symbol-order={}", t.path("missing-dir/order.txt").display());
    let (_, output) = t.link_to("failed.out", &[&first], &[&flag, "-e", "_main", "-static"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("cannot open"));
}

/// Names are interned on a thread of their own from 32,768 symbols; such a
/// link once wrote its timings to stderr.
#[test]
fn links_of_many_symbols_print_nothing() {
    let Some(t) = Md::with_tools() else { return };
    let mut source = String::from(".text\n.globl _main\n_main: ret\n");
    for symbol in 0..1 << 15 {
        source.push_str(&format!(".globl _f{symbol}\n_f{symbol}: ret\n"));
    }
    let object = t.cc("many.s", &source);
    let (_, output) = t.link_to("many.out", &[&object], &["-static", "-e", "_main", "--threads=4"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && output.stdout.is_empty() && stderr.is_empty(), "{stderr}");
}

fn error_text(output: &std::process::Output) -> String {
    assert!(!output.status.success(), "the link succeeded");
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// Every undefined symbol is reported, up to `--error-limit`, with the
/// functions and source lines referring to it, the entry point and `-u`
/// included, as ld64.lld does.
#[test]
fn every_undefined_symbol_is_reported_with_its_references() {
    let Some(t) = Md::with_tools() else { return };
    let sdk = Sdk::stand_in();
    let source = "extern int zero(void), one(void), two(void);\nint f(void) {\n  return zero();\n}\n\
                  int g(void) {\n  return two() + one() + one() + one() + one();\n}\n";
    for arch in ["arm64", "x86_64"] {
        let target = format!("--target={arch}-apple-macos13");
        let debug = t.cc_with("lines.c", source, &[&target, "-g", "-O0"]);
        let plain = t.cc_with("plain.c", "extern int three(void);\nint h(void) { return three(); }\n", &[&target]);
        let base = sdk.with(&["-arch", arch, "-platform_version", "macos", "13", "13", "-u", "_root"]);
        let error = error_text(&t.link_to("undefined.out", &[&debug, &plain], &base).1);
        let place = |text: &str| error.find(text).unwrap_or_else(|| panic!("{arch}: no {text:?} in {error}"));
        let order = [
            place("undefined symbol: _main\n>>> referenced by the entry point"),
            place("undefined symbol: _root\n>>> referenced by -u"),
            place("undefined symbol: _zero\n>>> referenced by lines.c:3"),
            place("undefined symbol: _three\n>>> referenced by "),
        ];
        assert!(order.is_sorted(), "{arch}: {error}");
        place("undefined symbol: _one\n>>> referenced by lines.c:6");
        place("undefined symbol: _two\n>>> referenced by lines.c:6");
        assert!(error.contains("lines.o:(symbol _f+0x") && error.contains("plain.o:(symbol _h+0x"), "{arch}: {error}");
        assert!(error.contains(">>> referenced 1 more times"), "{arch}: {error}");
        for threads in ["--threads=1", "--threads=4"] {
            let again = [&base[..], &[threads]].concat();
            assert_eq!(error, error_text(&t.link_to("undefined.out", &[&debug, &plain], &again).1), "{arch}");
        }
        let limited = [&base[..], &["--error-limit=2"]].concat();
        let limited = error_text(&t.link_to("undefined.out", &[&debug, &plain], &limited).1);
        assert_eq!(limited.matches("undefined symbol: ").count(), 2, "{arch}: {limited}");
        assert!(limited.contains("too many errors emitted"), "{arch}: {limited}");
    }
}

/// Every symbol defined twice is reported, with each file, archive members
/// included, that defines it. A source's directory follows its name if the
/// debug information has one, which depends on where the checkout is.
#[test]
fn every_duplicate_symbol_is_reported_with_its_definitions() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let main =
        t.cc_with("dup_main.c", "int a = 1;\nint b(void) { return 2; }\nint main(void) { return 0; }\n", &["-g"]);
    let other = t.cc("dup_other.c", "int a = 3;\nint b(void) { return 4; }\n");
    let archive = t.archive("libdup.a", &[&other]);
    let flags = ["-static", "-e", "_main", "-force_load", archive.to_str().unwrap()];
    let error = error_text(&t.link_to("dup.out", &[&main], &flags).1);
    assert!(error.contains("duplicate symbol: _a\n>>> defined in "), "{error}");
    assert!(
        error.contains("duplicate symbol: _b\n>>> defined in ") && error.contains(">>> defined in dup_main.c:2"),
        "{error}"
    );
    assert_eq!(error.matches("libdup.a(dup_other.o)").count(), 2, "{error}");
    let limited = error_text(&t.link_to("dup.out", &[&main], &[&flags[..], &["--error-limit=1"]].concat()).1);
    assert_eq!(limited.matches("duplicate symbol: ").count(), 1, "{limited}");
}

/// A library an object asks for that is not found may be why a symbol is
/// undefined: ld64.lld warns about it then, without `--strict-auto-link`.
#[test]
fn undefined_symbols_name_the_missing_auto_linked_libraries() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let sdk = Sdk::stand_in();
    let object = t.cc(
        "auto.c",
        "__asm__(\".linker_option \\\"-lgone\\\"\");\nint gone(void);\nint main(void) { return gone(); }\n",
    );
    let flags = sdk.with(&["-arch", "arm64", "-platform_version", "macos", "13", "13"]);
    let error = error_text(&t.link_to("auto.out", &[&object], &flags).1);
    assert!(error.contains("undefined symbol: _gone"), "{error}");
    assert_eq!(error.matches("auto-linked library not found for -lgone").count(), 1, "{error}");
}

/// Every library and framework that is not found is reported, as ld64.lld
/// does, not the first alone.
#[test]
fn every_missing_library_is_reported() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let object = t.cc("missing_libs.c", "int main(void) { return 0; }\n");
    let error = error_text(&t.link_to("missing.out", &[&object], &["-lgone1", "-lgone2", "-framework", "Gone3"]).1);
    for name in ["library -lgone1 not found", "library -lgone2 not found", "framework Gone3 not found"] {
        assert_eq!(error.matches(name).count(), 1, "{error}");
    }
    // The search stops with the last error that is printed: all of these would take minutes.
    let dirs = (0..1_000).map(|at| {
        let dir = t.path(&format!("libs/{at}"));
        std::fs::create_dir_all(&dir).unwrap();
        format!("-L{}", dir.display().to_string().replace('\\', "/"))
    });
    // Too long for a command line on Windows.
    let many: Vec<_> = dirs.chain((0..20_000).map(|at| format!("-lgone{at}"))).collect();
    std::fs::write(t.path("many.rsp"), many.join("\n")).unwrap();
    let many = format!("@{}", t.path("many.rsp").display());
    let error = error_text(&t.link_to("missing.out", &[&object], &[&many, "--error-limit=2"]).1);
    assert!(error.contains("-lgone0 not found") && error.contains("-lgone1 not found"), "{error}");
    assert!(!error.contains("-lgone2 not found") && error.contains("too many errors"), "{error}");
}

/// A thread-local reference to an ordinary variable names both the object
/// making it and the variable.
#[test]
fn a_thread_local_mismatch_names_the_symbol_and_the_object() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let sdk = Sdk::stand_in();
    let user = t.cc("tlv_user.c", "extern __thread int v;\nint main(void) { return v; }\n");
    let plain = t.cc("tlv_plain.c", "int v = 1;\n");
    let flags = sdk.with(&["-arch", "arm64", "-platform_version", "macos", "13", "13"]);
    let error = error_text(&t.link_to("tlv_mismatch.out", &[&user, &plain], &flags).1);
    assert!(error.contains("tlv_user.o: TLV relocation requires that symbol _v be thread-local"), "{error}");
}

/// Two bitcode inputs defining a symbol are both named, which LLVM's own
/// error does not do.
#[test]
fn duplicate_bitcode_symbols_name_their_inputs() {
    let Some(t) = Md::with_tools() else { return };
    if !cfg!(target_os = "linux") {
        return; // The other hosts' libLTO may not read this clang's bitcode.
    }
    let one = t.cc_with("lto_one.c", "int twice(void) { return 1; }\nint main(void) { return 0; }\n", &["-flto"]);
    let two = t.cc_with("lto_two.c", "int twice(void) { return 2; }\n", &["-flto"]);
    let sdk = Sdk::stand_in();
    let flags = sdk.with(&["-arch", "arm64", "-platform_version", "macos", "13", "13"]);
    let error = error_text(&t.link_to("lto_dup.out", &[&one, &two], &flags).1);
    assert!(error.contains("duplicate symbol: _twice\n>>> defined in "), "{error}");
    assert!(error.contains("lto_one.o") && error.contains("lto_two.o"), "{error}");
}

const TARGET: [&str; 6] = ["-arch", "arm64", "-platform_version", "macos", "13", "13"];

/// `-undefined warning` says where each symbol is referenced from, and
/// warns once about each, as ld64.lld does.
#[test]
fn undefined_warnings_name_their_references() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let source = "extern int one(void), two(void);\nint (*pointer)(void) = two;\n\
                  __attribute__((constructor)) static void start(void) { two(); }\n\
                  int main(void) {\n  return one();\n}\n";
    let object = t.cc_with("warned.c", source, &["-g"]);
    let sdk = Sdk::stand_in();
    let base = sdk.with(&TARGET);
    let flags = ["-flat_namespace", "-undefined", "warning", "-u", "_root", "-u", "_one"];
    let output = t.link_to("warned.out", &[&object], &[&base[..], &flags].concat()).1;
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{text}");
    for name in ["_one", "_two", "_root"] {
        assert_eq!(
            text.matches(&format!("warning: undefined symbol: {name}\n>>> referenced by ")).count(),
            1,
            "{text}"
        );
    }
    assert!(text.contains(">>> referenced by warned.c:5") && text.contains("warned.o:(symbol _main+0x"), "{text}");
    assert_eq!(text.matches(">>> referenced by -u").count(), 2, "{text}");
}

/// A link with both undefined and duplicate symbols reports both, sharing
/// `--error-limit`.
#[test]
fn undefined_and_duplicate_symbols_are_both_reported() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let one = t.cc("both_one.c", "int gone(void);\nint twice(void) { return 1; }\nint main(void) { return gone(); }\n");
    let two = t.cc("both_two.c", "int lost(void);\nint twice(void) { return lost(); }\n");
    let sdk = Sdk::stand_in();
    let base = sdk.with(&TARGET);
    for extra in [&[][..], &["-dead_strip"]] {
        let error = error_text(&t.link_to("both.out", &[&one, &two], &[&base[..], extra].concat()).1);
        let at = |text: &str| error.find(text).unwrap_or_else(|| panic!("no {text:?} in {error}"));
        assert!(at("undefined symbol: _gone\n") < at("duplicate symbol: _twice\n"), "{error}");
    }
    let error = error_text(&t.link_to("both.out", &[&one, &two], &[&base[..], &["--error-limit=1"]].concat()).1);
    assert!(error.contains("undefined symbol: ") && !error.contains("duplicate symbol: "), "{error}");
    assert!(error.contains("too many errors emitted"), "{error}");
    // Without an undefined symbol, whatever else fails: the duplicates.
    let two = t.cc("both_three.c", "int twice(void) { return 2; }\nint gone(void) { return 1; }\n");
    let error = error_text(&t.link_to("both.out", &[&one, &two], &base).1);
    assert!(error.contains("duplicate symbol: _twice\n") && !error.contains("undefined"), "{error}");
}

/// Every input that is missing or cannot be read is reported, in
/// command-line order, up to `--error-limit`.
#[test]
fn every_unusable_input_is_reported() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let object = t.cc("usable.c", "int main(void) { return 0; }\n");
    let whole = std::fs::read(&object).unwrap();
    let write = |name: &str, bytes: &[u8]| {
        let path = object.with_file_name(name);
        std::fs::write(&path, bytes).unwrap();
        path
    };
    let short = write("short.o", &whole[..60]);
    let mut fat = Vec::new();
    for word in [0xcafe_babe_u32, 1, 0x0100_000c, 0, 4096, 1 << 20, 12] {
        fat.extend_from_slice(&word.to_be_bytes());
    }
    let fat = write("short_fat.o", &fat);
    // A dynamic library's header and nothing of its load commands.
    let mut dylib = whole[..32].to_vec();
    dylib[12] = 6;
    let dylib = write("short.dylib", &dylib);
    let gone = object.with_file_name("gone.o");
    let sdk = Sdk::stand_in();
    let base = sdk.with(&TARGET);
    for threads in ["--threads=1", "--threads=8"] {
        let flags = [&base[..], &["-lnowhere", threads]].concat();
        let inputs: [&Path; 4] = [&object, &short, &gone, &fat];
        let error = error_text(&t.link_to("unusable.out", &inputs, &flags).1);
        let at = |text: &str| error.find(text).unwrap_or_else(|| panic!("no {text:?} in {error}"));
        let order = [&short, &gone, &fat].map(|path| at(&format!("{}: ", path.display())));
        assert!(order.is_sorted(), "{error}");
        at("library -lnowhere not found");
        assert_eq!(error.matches(": error").count(), 4, "{error}");
        let limited = [&flags[..], &["--error-limit=2"]].concat();
        let limited = error_text(&t.link_to("unusable.out", &inputs, &limited).1);
        assert!(limited.contains("too many errors emitted"), "{limited}");
        assert_eq!(limited.matches(": error").count(), 3, "{limited}");
    }
    // A library is parsed once every input is read.
    let error = error_text(&t.link_to("unusable.out", &[&object, &dylib], &base).1);
    assert!(error.contains(&format!("{}: ", dylib.display())), "{error}");
}

/// Objects for another platform are all named, with both platforms' names.
#[test]
fn every_platform_mismatch_is_reported_by_name() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let main = t.cc("platform_main.c", "int main(void) { return 0; }\n");
    let phone = t.cc_with("phone.c", "int phone;\n", &["--target=arm64-apple-ios16"]);
    let simulator = t.cc_with("simulator.c", "int simulator;\n", &["--target=arm64-apple-ios16-simulator"]);
    let sdk = Sdk::stand_in();
    let base = sdk.with(&TARGET);
    let error = error_text(&t.link_to("platform.out", &[&main, &phone, &simulator], &base).1);
    for name in ["phone.o has platform iOS", "simulator.o has platform iOS"] {
        assert!(error.contains(name), "{error}");
    }
    assert_eq!(error.matches("which is different from target platform macOS").count(), 2, "{error}");
}

/// Every unknown option is reported, and a deployment target that is no
/// version is not called a dylib's.
#[test]
fn every_unknown_option_is_reported() {
    let t = Md::new();
    let mut command = Command::new(bald_test_support_base::bald_executable());
    let output = command.args(["-flavor", "darwin", "-arch", "arm64", "-zork", "-zork2"]).output().unwrap();
    let error = error_text(&output);
    assert!(error.contains("unknown argument: -zork\n") && error.contains("unknown argument: -zork2"), "{error}");
    let error = error_text(&t.link_to("options.out", &[], &["-platform_version", "macos", "13.x", "13"]).1);
    assert!(error.contains("bad deployment version \"13.x\""), "{error}");
}

/// Every relocation out of range is reported, in input order whatever the
/// threads, with its place and symbol.
#[test]
fn every_out_of_range_relocation_is_reported() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let main = t.cc("range_main.c", "int main(void) { return 0; }\n");
    let far = t.cc("range_far.c", "__asm__(\".globl _far\\n_far = 0x4000000000\");\n");
    let objects: Vec<PathBuf> = (0..8)
        .map(|index| {
            let name = format!("int range{index}(void) {{ return far() + far(); }}\n");
            t.cc(&format!("range{index}.c"), &format!("int far(void);\n{name}"))
        })
        .collect();
    let inputs: Vec<&Path> = [&main, &far].into_iter().chain(&objects).map(PathBuf::as_path).collect();
    let sdk = Sdk::stand_in();
    let base = sdk.with(&TARGET);
    let link = |extra: &[&str]| error_text(&t.link_to("range.out", &inputs, &[&base[..], extra].concat()).1);
    let error = link(&["--threads=1"]);
    assert_eq!(error.matches("BRANCH26 out of range; references _far").count(), 16, "{error}");
    let places: Vec<usize> =
        (0..8).map(|index| error.find(&format!("range{index}.o:(symbol _range{index}+0x")).expect(&error)).collect();
    assert!(places.is_sorted(), "{error}");
    for _ in 0..4 {
        assert_eq!(link(&["--threads=8"]), error);
    }
    let limited = link(&["--error-limit=3"]);
    assert_eq!(limited.matches("out of range").count(), 3, "{limited}");
    assert!(limited.contains("too many errors emitted"), "{limited}");
}

/// `-r` reports every duplicate symbol, as a full link does.
#[test]
fn relocatable_links_report_every_duplicate_symbol() {
    skip_unless!(have_arm64_clang(), "skipping: no arm64 Mach-O clang");
    let t = Md::new();
    let one = t.cc("partial_one.c", "int a = 1;\nint b = 2;\n__attribute__((weak)) int c = 3;\n");
    let two = t.cc("partial_two.c", "int a = 1;\nint b = 2;\n__attribute__((weak)) int c = 3;\n");
    let error = error_text(&t.link_to("partial.o", &[&one, &two], &["-r"]).1);
    for name in ["_a", "_b"] {
        assert!(error.contains(&format!("duplicate symbol: {name}\n>>> defined in ")), "{error}");
    }
    assert!(!error.contains("_c") && error.contains("partial_one.o") && error.contains("partial_two.o"), "{error}");
}
