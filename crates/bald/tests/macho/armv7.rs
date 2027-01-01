use bald_test_support_macho::macho::{Md, objdump};

fn system_stub(t: &Md, symbols: &str) -> std::path::PathBuf {
    let path = t.path("libSystem.tbd");
    let text = format!(
        "--- !tapi-tbd-v1
archs: [ armv7 ]
platform: ios
install-name: /usr/lib/libSystem.B.dylib
exports:
  - archs: [ armv7 ]
    symbols: [ {symbols} ]
...
"
    );
    std::fs::write(&path, text).unwrap();
    path
}

#[test]
fn armv7_links_thumb_code_imports_and_partial_objects() {
    let Some(t) = Md::with_tools() else { return };
    let source = r#"
extern int ext_data;
extern int ext_fn(int);
static int local_fn(int x) { return x + 3; }
int *data_ptr = &ext_data;
int main(void) { return local_fn(ext_fn(ext_data)); }
"#;
    let input = t.cc_for("armv7-apple-ios", "input.c", source);
    let stub = system_stub(&t, "_ext_fn, _ext_data");
    let base = ["-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"];
    let exe = t.link_to_ok("app", &[&input, &stub], &base);
    let bytes = std::fs::read(&exe).unwrap();
    assert_eq!(section(&bytes, "__stubs").1.len(), 16);
    assert!(!bytes.windows(14).any(|w| w == b"__thumb_thunks"));
    assert_eq!(&bytes[..8], &[0xce, 0xfa, 0xed, 0xfe, 12, 0, 0, 0]);
    let disassembly = objdump(&["--macho", "--disassemble"], &exe);
    assert!(disassembly.contains("blx") && disassembly.contains("_ext_fn"), "{disassembly}");
    assert!(disassembly.contains("_local_fn") && disassembly.contains("movw"), "{disassembly}");
    let binds = objdump(&["--macho", "--bind"], &exe);
    assert!(binds.contains("_ext_fn") && binds.contains("_ext_data"), "{binds}");
    for (name, mode, filetype) in [("bundle", "-bundle", 8u32), ("lib.dylib", "-dylib", 6)] {
        let out =
            t.link_to_ok(name, &[&input, &stub], &[mode, "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"]);
        let b = std::fs::read(out).unwrap();
        assert_eq!(u32::from_le_bytes(b[12..16].try_into().unwrap()), filetype);
    }
    let partial =
        t.link_to_ok("partial.o", &[&input], &["-r", "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"]);
    let roundtrip = t.link_to_ok("roundtrip", &[&partial, &stub], &base);
    let binds = objdump(&["--macho", "--bind"], &roundtrip);
    assert!(binds.contains("_ext_fn") && binds.contains("_ext_data"), "{binds}");
    let disassembly = objdump(&["--macho", "--disassemble"], &roundtrip);
    assert!(disassembly.contains("blx") && disassembly.contains("_local_fn"), "{disassembly}");
}

#[test]
fn armv7_scattered_thumb_branch_keeps_its_addend() {
    let Some(t) = Md::with_tools() else { return };
    let source = ".syntax unified\n.thumb\n.globl _foo\n.thumb_func _foo\n_foo:\n nop\n nop\n nop\n.globl _caller\n.thumb_func _caller\n_caller:\n bl _foo+2\n bx lr\n";
    let input = t.cc_for("armv7-apple-ios", "branch.s", source);
    let flags = ["-static", "-e", "_caller", "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"];
    let output = t.link_to_ok("branch", &[&input], &flags);
    let disassembly = objdump(&["--macho", "--disassemble", "--no-symbolic-operands"], &output);
    let mut lines = disassembly.lines();
    lines.find(|line| line.trim() == "_foo:").unwrap();
    let address = lines.next().unwrap().trim().split(':').next().unwrap();
    let address = u64::from_str_radix(address, 16).unwrap();
    let branch = lines.find(|line| line.contains("\tbl\t")).unwrap();
    let target = branch.split("0x").last().unwrap().split_whitespace().next().unwrap();
    assert_eq!(u64::from_str_radix(target, 16).unwrap(), address + 2, "{disassembly}");
}

#[test]
fn armv7_static_thumb_entry_retains_low_bit() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.cc_for("armv7-apple-ios", "static.c", "int main(void) { return 42; }");
    let exe = t.link_to_ok(
        "static",
        &[&input],
        &["-static", "-e", "_main", "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"],
    );
    let header = objdump(&["--macho", "--all-headers"], &exe);
    assert!(header.contains("ARM_THREAD_STATE"), "{header}");
    let bytes = std::fs::read(exe).unwrap();
    let mut at = 28;
    for _ in 0..u32::from_le_bytes(bytes[16..20].try_into().unwrap()) {
        let cmd = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        let size = u32::from_le_bytes(bytes[at + 4..at + 8].try_into().unwrap()) as usize;
        if cmd == 5 {
            let pc = u32::from_le_bytes(bytes[at + 76..at + 80].try_into().unwrap());
            assert_eq!(pc & 1, 1, "Thumb entry PC must have bit 0 set");
            return;
        }
        at += size;
    }
    panic!("missing LC_UNIXTHREAD");
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

// Read 32-bit LC_SEGMENT records independently of the linker's parser.
fn section<'a>(bytes: &'a [u8], name: &str) -> (u32, &'a [u8]) {
    let mut cmd = 28;
    for _ in 0..word(bytes, 16) {
        if word(bytes, cmd) == 1 {
            for i in 0..word(bytes, cmd + 48) as usize {
                let at = cmd + 56 + i * 68;
                if bytes[at..at + 16].split(|&b| b == 0).next() == Some(name.as_bytes()) {
                    let offset = word(bytes, at + 40) as usize;
                    return (word(bytes, at + 32), &bytes[offset..offset + word(bytes, at + 36) as usize]);
                }
            }
        }
        cmd += word(bytes, cmd + 4) as usize;
    }
    panic!("missing section {name}");
}

#[test]
fn thumb_function_pointer_survives_partial_and_final_links() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.cc_for(
        "armv7-apple-ios",
        "ptr.c",
        "static int foo(void) { return 123; } int (*ptr)(void) = &foo; int main(void) { return ptr(); }",
    );
    let partial =
        t.link_to_ok("partial.o", &[&input], &["-r", "-arch", "armv7", "-platform_version", "ios", "9.0", "10.0"]);
    for file in [input, partial] {
        let output = t.link_to_ok(
            "app",
            &[&file],
            &["-static", "-e", "_main", "-arch", "armv7", "-platform_version", "ios", "9.0", "10.0"],
        );
        let bytes = std::fs::read(&output).unwrap();
        let disasm = objdump(&["--macho", "--disassemble"], &output);
        let line = disasm.split_once("_foo:").unwrap().1.trim_start().split_once(':').unwrap().0;
        let foo = u32::from_str_radix(line, 16).unwrap();
        let (_, data) = section(&bytes, "__data");
        assert_eq!(word(data, 0), foo | 1);
    }
}

#[test]
fn thumb_export_carries_state_in_the_trie() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.cc_for("armv7-apple-ios", "bar.c", "int bar(void) {return 42;}");
    let dylib =
        t.link_to_ok("lib.dylib", &[&input], &["-dylib", "-arch", "armv7", "-platform_version", "ios", "9.0", "10.0"]);
    let trie = objdump(&["--macho", "--exports-trie"], &dylib);
    let line = trie.lines().find(|line| line.ends_with(" _bar")).unwrap();
    let hex = line.split_whitespace().next().unwrap().trim_start_matches("0x");
    let bytes = std::fs::read(dylib).unwrap();
    assert_eq!(u32::from_str_radix(hex, 16).unwrap(), section(&bytes, "__text").0 | 1);
}

#[test]
fn thumb_tail_jump_to_import_preserves_lr() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios"],
        "tail.c",
        "extern int fn(int); int foo(int x) { return fn(x); }",
        &["-O2"],
    );
    let stub = system_stub(&t, "_fn");
    let output = t.link_to_ok(
        "tail",
        &[&input, &stub],
        &["-e", "_foo", "-arch", "armv7", "-platform_version", "ios", "9.0", "10.0"],
    );
    let bytes = std::fs::read(&output).unwrap();
    let (stub, stubs) = section(&bytes, "__stubs");
    assert_eq!(stubs.len(), 16);
    let (base, tails) = section(&bytes, "__thumb_thunks");
    assert_eq!(tails.len(), 8);
    let mut cmd = 28;
    let mut entry = None;
    for _ in 0..word(&bytes, 16) {
        if word(&bytes, cmd) == 0x8000_0028 {
            entry = Some(word(&bytes, cmd + 8));
        }
        cmd += word(&bytes, cmd + 4) as usize;
    }
    assert_eq!(entry.unwrap() & 1, 1, "LC_MAIN must enter Thumb state");
    let disasm = objdump(&["--macho", "--disassemble", "--no-symbolic-operands"], &output);
    let branch = disasm.lines().find(|line| line.contains("\tb.w\t")).unwrap_or_else(|| panic!("{disasm}"));
    let target = branch.split_once("0x").unwrap().1.split_whitespace().next().unwrap();
    let offset = (u32::from_str_radix(target, 16).unwrap() - base) as usize;
    assert_eq!(&tails[offset..offset + 4], &[0x78, 0x47, 0x00, 0xbf]); // bx pc; nop
    let jump = word(tails, offset + 4);
    assert_eq!(jump >> 24, 0xea); // ARM B, no link
    assert_eq!(base.wrapping_add(offset as u32 + 12).wrapping_add_signed((jump << 8) as i32 >> 6), stub);
}

#[test]
fn only_tail_called_imports_get_a_shared_veneer() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios"],
        "mixed.c",
        "extern int fn(int); extern int other(int);
         int a(int x) { return fn(x); }
         int b(int x) { return fn(x + 1); }
         int c(int x) { return fn(x) + other(x); }",
        &["-O2"],
    );
    let stub = system_stub(&t, "_fn, _other");
    let exe = t.link_to_ok(
        "mixed",
        &[&input, &stub],
        &["-e", "_a", "-arch", "armv7", "-platform_version", "ios", "9.0", "10.0"],
    );
    let bytes = std::fs::read(&exe).unwrap();
    assert_eq!(section(&bytes, "__stubs").1.len(), 32);
    let (tail, code) = section(&bytes, "__thumb_thunks");
    assert_eq!(code.len(), 8);
    let disasm = objdump(&["--macho", "--disassemble", "--no-symbolic-operands"], &exe);
    let targets: Vec<_> = disasm
        .lines()
        .filter(|l| l.contains("\tb.w\t"))
        .map(|l| {
            let target = l.split_once("0x").unwrap().1.split_whitespace().next().unwrap();
            u32::from_str_radix(target, 16).unwrap()
        })
        .collect();
    assert_eq!(targets, [tail, tail], "{disasm}");
    assert_eq!(disasm.matches("\tblx\t").count(), 2, "{disasm}");
}

/// ld64 sets the Thumb bit on a Thumb function's `LC_FUNCTION_STARTS`
/// entry (as on its export), so tools reading a stripped image decode it
/// as Thumb; an ARM function's entry stays even.
#[test]
fn thumb_function_start_carries_the_thumb_bit() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios"],
        "starts.s",
        ".syntax unified\n.text\n.align 2\n.arm\n.globl _arm\n_arm:\nbx lr\n\
         .thumb\n.thumb_func _thumb\n.globl _thumb\n_thumb:\nbx lr\n",
        &[],
    );
    let dylib =
        t.link_to_ok("lib.dylib", &[&input], &["-dylib", "-arch", "armv7", "-platform_version", "ios", "9.0", "10.0"]);
    let bytes = std::fs::read(&dylib).unwrap();
    let text = section(&bytes, "__text").0;
    let starts: Vec<u32> = objdump(&["--macho", "--function-starts"], &dylib)
        .lines()
        .filter_map(|line| u32::from_str_radix(line.split_whitespace().next()?, 16).ok())
        .collect();
    assert_eq!(starts, [text, (text + 4) | 1], "{starts:x?}");
}

/// A `__thread_vars` descriptor is three pointers, so 12 bytes with its
/// template offset at byte 8 on armv7. Treated as 24-byte records with the
/// offset at byte 16, an even number of variables kept absolute addresses
/// (the wrong thread-local memory at run time) and an odd number was
/// refused as a partial descriptor.
#[test]
fn armv7_thread_local_descriptors_hold_template_offsets() {
    let Some(t) = Md::with_tools() else { return };
    let stub = system_stub(&t, "dyld_stub_binder, __tlv_bootstrap");
    let base = ["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
    for (name, source, expected) in [
        ("one", "__thread int t = 3;\nint main(void) { return t; }\n", vec![0u32]),
        ("two", "__thread int t = 3; __thread int u = 4;\nint main(void) { return t + u; }\n", vec![0, 4]),
    ] {
        let input = t.cc_for("armv7-apple-ios9", &format!("{name}.c"), source);
        let exe = t.link_to_ok(name, &[&input, &stub], &base);
        let bytes = std::fs::read(&exe).unwrap();
        let (_, descriptors) = section(&bytes, "__thread_vars");
        assert_eq!(descriptors.len(), 12 * expected.len(), "{name}");
        let mut offsets: Vec<u32> = descriptors.chunks(12).map(|record| word(record, 8)).collect();
        offsets.sort_unstable();
        assert_eq!(offsets, expected, "{name}");
    }
}

/// Position-independent armv7 code reaches a static through a scattered
/// SECTDIFF (`movw/movt` of `counter - (Lpc + 4)`), whose target is an
/// address, not a section ordinal. `-dead_strip` used to see no edge to
/// `__data` and stripped it, failing the link.
#[test]
fn armv7_dead_strip_keeps_section_difference_targets() {
    let Some(t) = Md::with_tools() else { return };
    let stub = system_stub(&t, "dyld_stub_binder");
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "counter.c",
        "static int counter = 5;\nint main(void) { return ++counter; }\n",
        &["-O2"],
    );
    let exe = t.link_to_ok(
        "app",
        &[&input, &stub],
        &["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0", "-dead_strip"],
    );
    let bytes = std::fs::read(&exe).unwrap();
    assert_eq!(word(section(&bytes, "__data").1, 0), 5);
}

/// armv7k `__eh_frame` FDEs name their function with a scattered SECTDIFF.
/// Pruning the FDE of a coalesced-away weak function read its scattered
/// marker as a section ordinal: `-r` panicked, and a final link kept the
/// dead FDE and failed on its relocation. A dropped FDE moves the ones
/// after it, whose PAIR (their own field's address) must move too.
#[test]
fn armv7k_frames_of_coalesced_weak_functions_are_pruned() {
    let Some(t) = Md::with_tools() else { return };
    let stub = t.path("libSystem.tbd");
    std::fs::write(
        &stub,
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ armv7k-watchos ]\ninstall-name: /usr/lib/libSystem.B.dylib\n\
         exports:\n  - targets: [ armv7k-watchos ]\n    symbols: [ dyld_stub_binder ]\n...\n",
    )
    .unwrap();
    let compile =
        |name: &str, source: &str| t.compile(&["clang", "-target", "armv7k-apple-watchos5"], name, source, &["-O0"]);
    // `wa` loses to b.c's strong definition; `wb`, in its own section, keeps
    // its FDE, which follows `wa`'s.
    let a = compile(
        "a.c",
        "__attribute__((weak)) int wa(int x) { return x * 2; }\n\
         __attribute__((section(\"__TEXT,__text2\"))) int wb(int x) { return x * 3; }\n",
    );
    let b = compile("b.c", "int wa(int x) { return x * 5; }\nint wb(int);\nint main(void) { return wa(1) + wb(2); }\n");
    let base = ["-arch", "armv7k", "-platform_version", "watchos", "5.0", "5.0"];
    let partial = t.link_to_ok("partial.o", &[&a, &b], &[&["-r"], &base[..]].concat());
    for (name, inputs) in [("direct", vec![a.as_path(), &b, &stub]), ("roundtrip", vec![partial.as_path(), &stub])] {
        let exe = t.link_to_ok(name, &inputs, &base);
        let symbols = objdump(&["--macho", "-t"], &exe);
        let address = |symbol: &str| {
            let line = symbols.lines().find(|line| line.ends_with(&format!(" {symbol}"))).unwrap();
            u32::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
        };
        // Each FDE's pc range starts at its Thumb function, with the Thumb bit.
        let frames = objdump(&["--macho", "--dwarf=frames"], &exe);
        let mut starts: Vec<u32> = frames
            .lines()
            .filter_map(|line| line.split_once(" FDE ")?.1.split_once("pc=")?.1.split_once("..."))
            .map(|(start, _)| u64::from_str_radix(start, 16).unwrap() as u32)
            .collect();
        starts.sort_unstable();
        let mut expected = vec![address("_wa") | 1, address("_wb") | 1];
        expected.sort_unstable();
        assert_eq!(starts, expected, "{name}:\n{frames}");
    }
}

/// The assembler leaves a Thumb `bl` to an ARM function in the same object
/// as written, with a section-based relocation; the linker must turn it into
/// `blx` from the callee's mode, or the call runs ARM code in Thumb state.
#[test]
fn thumb_calls_to_local_arm_functions_switch_mode() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "calls.s",
        ".syntax unified\n.text\n.thumb\n.thumb_func _main\n.globl _main\n_main:\npush {r7, lr}\nbl _arm\n\
         pop {r7, pc}\n.section __TEXT,__arm,regular,pure_instructions\n.arm\n.align 2\n_arm:\nbx lr\n",
        &[],
    );
    let stub = system_stub(&t, "dyld_stub_binder");
    let exe = t.link_to_ok("calls", &[&input, &stub], &["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"]);
    let text = objdump(&["--macho", "-d"], &exe);
    assert!(text.lines().any(|line| line.contains("blx") && line.contains("_arm")), "{text}");
}

/// armv7 code reaches another object's thread-local variable through a
/// `__thread_ptr` slot named only by the indirect symbol table. Without a
/// fixup the slot stayed 0 and the first access called through null.
#[test]
fn armv7_thread_local_pointer_slots_are_fixed_up() {
    let Some(t) = Md::with_tools() else { return };
    let stub = system_stub(&t, "dyld_stub_binder, __tlv_bootstrap");
    let definer = t.cc_for("armv7-apple-ios10", "def.c", "__thread int tx = 7;\n");
    let user = t.cc_for("armv7-apple-ios10", "use.c", "extern __thread int tx;\nint main(void) { return tx; }\n");
    let exe =
        t.link_to_ok("tlv", &[&user, &definer, &stub], &["-arch", "armv7", "-platform_version", "ios", "10.0", "10.0"]);
    let rebases = objdump(&["--macho", "--rebase"], &exe);
    assert!(rebases.lines().any(|line| line.contains("__thread_ptr")), "{rebases}");
    let indirect = objdump(&["--macho", "--indirect-symbols"], &exe);
    assert!(!indirect.contains("extends past"), "{indirect}");
}

/// Each object reaches its copy of a weak hidden variable through scattered
/// movw/movt section differences, which name the copy by input address. The
/// losing copy must fold onto the kept one, not be left unplaced.
#[test]
fn scattered_references_to_losing_weak_copies_reach_the_kept_one() {
    let Some(t) = Md::with_tools() else { return };
    let stub = system_stub(&t, "dyld_stub_binder");
    let weak = "__attribute__((weak, visibility(\"hidden\"))) int w = 1;\n";
    let one = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "one.c",
        &format!("{weak}int *get1(void) {{ return &w; }}\n"),
        &["-O1"],
    );
    let two = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "two.c",
        &format!("{weak}int *get2(void) {{ return &w; }}\nint main(void) {{ return 0; }}\n"),
        &["-O1"],
    );
    let exe = t.link_to_ok("weak", &[&one, &two, &stub], &["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"]);
    let symbols = objdump(&["--macho", "--syms"], &exe);
    assert_eq!(symbols.lines().filter(|line| line.ends_with(" _w")).count(), 1, "{symbols}");
}

/// A pointer to a Thumb weak definition in the same object holds the
/// definition's address with the Thumb bit set. The weak bind's addend is
/// the rest: dyld binds to the address with the bit already set, so an
/// addend of 1 would point past the function's first byte.
#[test]
fn weak_binds_to_thumb_definitions_drop_the_thumb_bit() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios9", "-mthumb"],
        "weak.c",
        "__attribute__((weak, noinline)) int wk(int x) { return x * 7; }\n\
         int (*pw)(int) = wk;\n\
         int main(int c, char **v) { return pw(c); }\n",
        &["-O1"],
    );
    let stub = system_stub(&t, "dyld_stub_binder");
    let exe = t.link_to_ok("app", &[&input, &stub], &["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"]);
    let binds = objdump(&["--macho", "--weak-bind"], &exe);
    let line = binds.lines().find(|line| line.ends_with("_wk")).unwrap_or_else(|| panic!("{binds}"));
    assert!(line.split_whitespace().nth(4) == Some("0"), "{binds}");
}

/// A movw/movt pair holds an absolute address that no dyld fixup can patch,
/// so a slidable image cannot take an in-image address that way. Linking one
/// silently left the address unslid.
#[test]
fn absolute_movw_movt_is_refused_in_slidable_images() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios9", "-mthumb"],
        "nopic.c",
        "int counter = 5;\nint bump(void) { return ++counter; }\nint main(void) { return bump(); }\n",
        &["-O1", "-mdynamic-no-pic"],
    );
    let relocations = objdump(&["--macho", "-r"], &input);
    assert!(relocations.contains(" HALF "), "{relocations}");
    let stub = system_stub(&t, "dyld_stub_binder");
    let base = ["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
    for extra in [&[][..], &["-dylib", "-install_name", "/x/a.dylib"][..]] {
        let args: Vec<&str> = base.iter().chain(extra).copied().collect();
        let (_, out) = t.link_to("slid", &[&input, &stub], &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains("movw/movt"), "{args:?}: {stderr}");
    }
    let args: Vec<&str> = base.iter().chain(&["-no_pie"]).copied().collect();
    t.link_to_ok("fixed", &[&input, &stub], &args);
}

/// So is an absolute pointer word in `__TEXT`, as an ARM literal pool or a
/// `__TEXT,__const` table holds: dyld slides text only for i386, and the
/// signed text pages cannot be written, so a rebase or bind there faulted
/// or broke the signature at launch.
#[test]
fn absolute_pointers_in_text_are_refused_in_slidable_images() {
    let Some(t) = Md::with_tools() else { return };
    let source = |name: &str, target: &str| {
        let src = format!(
            ".syntax unified\n.text\n.globl _main\n.arm\n_main:\n  ldr r0, L1\n  ldr r0, [r0]\n  bx lr\n\
             L1: .long {target}\n.data\n.globl _g\n_g: .long 5\n"
        );
        t.compile(&["clang", "-target", "armv7-apple-ios9"], name, &src, &[])
    };
    let rebased = source("rebased.s", "_g");
    let bound = source("bound.s", "dyld_stub_binder");
    let stub = system_stub(&t, "dyld_stub_binder");
    let base = ["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
    for (input, fixup) in [(&rebased, "rebase"), (&bound, "bind")] {
        for extra in [&[][..], &["-dylib", "-install_name", "/x/a.dylib"][..]] {
            let args: Vec<&str> = base.iter().chain(extra).copied().collect();
            let (_, out) = t.link_to("slid", &[input, &stub], &args);
            let stderr = String::from_utf8_lossy(&out.stderr);
            let expected = format!("needs a {fixup} (a text relocation)");
            assert!(!out.status.success() && stderr.contains(&expected), "{args:?}: {stderr}");
        }
    }
    let args: Vec<&str> = base.iter().chain(&["-no_pie"]).copied().collect();
    let fixed = t.link_to_ok("fixed", &[&rebased, &stub], &args);
    let rebases = objdump(&["--macho", "--rebase"], &fixed);
    assert!(!rebases.contains("__text"), "{rebases}");
}

/// A pointer to Thumb code that no symbol names, as `.thumb_func` on a
/// local label leaves it, carries the Thumb bit of the code holding it, as
/// ld64 takes it from the target's atom. Without it, a `blx` through the
/// pointer entered the Thumb code in ARM state.
#[test]
fn pointers_into_unnamed_thumb_code_carry_the_thumb_bit() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "helper.s",
        ".syntax unified\n.text\n.thumb\n.globl _main\n.thumb_func _main\n_main:\n  bx lr\n\
         .thumb_func Lhelper\nLhelper:\n  movs r0, #33\n  bx lr\n\
         .data\n.p2align 2\n.globl _ptr\n_ptr: .long Lhelper\n",
        &[],
    );
    let stub = system_stub(&t, "dyld_stub_binder");
    let image = t.link_to_ok("helper", &[&input, &stub], &["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"]);
    let bytes = std::fs::read(&image).unwrap();
    let (_, data) = section(&bytes, "__data");
    let main = bald_test_support_macho::macho::sym_addr(&image, "_main") as u32;
    // `_main` is 2 bytes (`bx lr`), so the helper follows it.
    assert_eq!(word(data, 0), (main + 2) | 1, "{:#x}", word(data, 0));
}

/// A call into Thumb code in a split section (here split by symbols, and
/// around a weak function) stays a Thumb `bl`, not an ARM `blx`.
#[test]
fn calls_into_split_thumb_sections_stay_thumb() {
    let Some(t) = Md::with_tools() else { return };
    let callee = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "callee.s",
        ".syntax unified\n.text\n.thumb\n.globl _f\n.weak_definition _f\n.thumb_func _f\n_f:\n  movs r0, #1\n  bx lr\n\
         .globl _g\n.thumb_func _g\n_g:\n  movs r0, #3\n  bx lr\n.subsections_via_symbols\n",
        &[],
    );
    let caller = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "caller.s",
        ".syntax unified\n.text\n.thumb\n.globl _main\n.thumb_func _main\n_main:\n  bl _g\n  bx lr\n.subsections_via_symbols\n",
        &[],
    );
    let stub = system_stub(&t, "dyld_stub_binder");
    for flags in [&[][..], &["-dead_strip"]] {
        let mut args = vec!["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
        args.extend(flags);
        let image = t.link_to_ok("split", &[&caller, &callee, &stub], &args);
        let bytes = std::fs::read(&image).unwrap();
        let (address, text) = section(&bytes, "__text");
        let main = bald_test_support_macho::macho::sym_addr(&image, "_main") as u32;
        let at = (main - address) as usize;
        let second = u16::from_le_bytes([text[at + 2], text[at + 3]]);
        // Bit 12 of a Thumb-2 call's second halfword: set for `bl`, clear for `blx`.
        assert_ne!(second & 0x1000, 0, "{flags:?}: call to _g is {second:#06x}, a blx");
    }
}

/// A weak function defined in ARM in one object and in Thumb in another:
/// every reference, including those from the object whose copy loses,
/// takes the chosen copy's mode.
#[test]
fn references_to_mixed_mode_weak_copies_take_the_winners_mode() {
    let Some(t) = Md::with_tools() else { return };
    let thumb = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "thumb.s",
        ".syntax unified\n.text\n.thumb\n.globl _main\n.thumb_func _main\n_main:\n  bl _wk\n  bx lr\n\
         .globl _wk\n.weak_definition _wk\n.private_extern _wk\n.p2align 2\n.thumb_func _wk\n_wk:\n  movs r0, #1\n  bx lr\n\
         .data\n.p2align 2\n.globl _tp\n_tp: .long _wk\n.subsections_via_symbols\n",
        &[],
    );
    let arm = t.compile(
        &["clang", "-target", "armv7-apple-ios9"],
        "arm.s",
        ".syntax unified\n.text\n.arm\n.globl _wk\n.weak_definition _wk\n.private_extern _wk\n_wk:\n  mov r0, #2\n  bx lr\n\
         .globl _arm_call\n_arm_call:\n  bl _wk\n  bx lr\n\
         .data\n.p2align 2\n.globl _ap\n_ap: .long _wk\n.subsections_via_symbols\n",
        &[],
    );
    let stub = system_stub(&t, "dyld_stub_binder");
    for (inputs, winner_thumb) in [([&arm, &thumb], false), ([&thumb, &arm], true)] {
        let image = t.link_to_ok(
            "mixed",
            &[inputs[0], inputs[1], &stub],
            &["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"],
        );
        let bytes = std::fs::read(&image).unwrap();
        let (_, data) = section(&bytes, "__data");
        let wk = bald_test_support_macho::macho::sym_addr(&image, "_wk") as u32;
        let want = wk | u32::from(winner_thumb);
        assert_eq!((word(data, 0), word(data, 4)), (want, want), "winner thumb: {winner_thumb}");
    }
}

/// A command-line alias of a Thumb function is a Thumb symbol too, also
/// when an export list hides it: without N_ARM_THUMB_DEF, debuggers and
/// disassemblers read the code under that name as ARM.
#[test]
fn hidden_alias_of_a_thumb_function_stays_thumb() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.compile(
        &["clang", "-target", "armv7-apple-ios"],
        "alias.s",
        ".syntax unified\n.text\n.thumb\n.thumb_func _f\n.globl _f\n_f:\nbx lr\n",
        &[],
    );
    let exports = t.path("exports");
    std::fs::write(&exports, "_f\n").unwrap();
    let exports = exports.to_str().unwrap();
    for list in [&["-exported_symbols_list", exports][..], &[]] {
        let flags = [&["-dylib", "-arch", "armv7", "-platform_version", "ios", "9.0", "10.0"][..], list].concat();
        let dylib = t.link_to_ok("alias.dylib", &[&input], &[&flags[..], &["-alias", "_f", "_g"]].concat());
        let symbols = bald_test_support_macho::macho::nm_with(&["-m"], &dylib);
        let alias = symbols.lines().find(|line| line.ends_with(" _g")).expect(&symbols);
        assert!(alias.contains("[Thumb]"), "{list:?}: {symbols}");
    }
}

/// `.long L_base+5` is a scattered pointer whose `r_value` is the "abc"
/// piece, but whose field reaches "XYZ": the pointer must follow "XYZ"
/// when it folds into another object's copy, and -dead_strip keep it.
/// `L_base+4` is the end of "abc", though "XYZ" starts there.
#[test]
fn scattered_pointers_reach_the_later_literal_their_offset_names() {
    let Some(t) = Md::with_tools() else { return };
    let stub = system_stub(&t, "dyld_stub_binder");
    let clang = ["clang", "-target", "armv7-apple-ios9"];
    let first = t.compile(
        &clang,
        "first.s",
        ".section __TEXT,__cstring,cstring_literals\n.asciz \"qq\"\n.asciz \"XYZ\"\n",
        &[],
    );
    for (offset, back, expected) in [(5, 0, &b"YZ\0"[..]), (4, 4, b"abc\0")] {
        let second = t.compile(
            &clang,
            "second.s",
            &format!(
                ".section __TEXT,__cstring,cstring_literals\nL_base: .asciz \"abc\"\n.asciz \"XYZ\"\n.asciz \"def\"\n\
                 .text\n.globl _main\n.p2align 2\n_main: bx lr\n\
                 .data\n.globl _ptr\n.no_dead_strip _ptr\n.p2align 2\n_ptr: .long L_base+{offset}\n\
                 .subsections_via_symbols\n"
            ),
            &[],
        );
        for strip in [false, true] {
            let mut flags = vec!["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
            if strip {
                flags.push("-dead_strip");
            }
            let exe = t.link_to_ok(if strip { "stripped" } else { "app" }, &[&first, &second, &stub], &flags);
            let bytes = std::fs::read(&exe).unwrap();
            let pointer = word(section(&bytes, "__data").1, 0);
            let (start, strings) = section(&bytes, "__cstring");
            let at = pointer.checked_sub(start).expect("pointer before __cstring") as usize;
            assert_eq!(strings[at - back..].get(..expected.len()), Some(expected), "+{offset} -dead_strip: {strip}");
        }
    }
}

/// armv7k frames name their function, LSDA and personality pointer by
/// scattered SECTDIFFs, whose symbol number is only a marker. `-dead_strip`
/// read it as a section and panicked; the frames and exception tables are
/// now kept as without it.
#[test]
fn armv7k_dead_strip_keeps_scattered_frame_references() {
    let Some(t) = Md::with_tools() else { return };
    let stub = t.path("libSystem.tbd");
    std::fs::write(
        &stub,
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ armv7k-watchos ]\ninstall-name: /usr/lib/libSystem.B.dylib\n\
         exports:\n  - targets: [ armv7k-watchos ]\n    symbols: [ dyld_stub_binder, ___cxa_allocate_exception, \
         ___cxa_throw, ___cxa_begin_catch, ___cxa_end_catch, ___gxx_personality_v0, __ZTIi, __Unwind_Resume ]\n...\n",
    )
    .unwrap();
    let object = t.compile(
        &["clang", "-target", "armv7k-apple-watchos5"],
        "throws.cpp",
        "void thrower(int x) { if (x) throw x; }\nint main() { try { thrower(3); } catch (int e) { return e; } return 0; }\n",
        &["-O1"],
    );
    let base = ["-arch", "armv7k", "-platform_version", "watchos", "5.0", "5.0"];
    let sections = |name: &str, flags: &[&str]| {
        let exe = t.link_to_ok(name, &[&object, &stub], &[&base[..], flags].concat());
        let headers = objdump(&["--macho", "-h"], &exe);
        headers
            .lines()
            .filter(|line| line.contains("__eh_frame") || line.contains("__gcc_except_tab"))
            .map(|line| line.split_whitespace().nth(2).unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    let kept = sections("plain", &[]);
    assert_eq!(kept.len(), 2, "{kept:?}");
    assert_eq!(sections("stripped", &["-dead_strip"]), kept);
}

/// A -r output writes `__nl_symbol_ptr` as plain data with relocations; a
/// final link merges it with another object's non-lazy pointer section
/// instead of refusing their different section types.
#[test]
fn partial_non_lazy_pointers_merge_with_an_objects() {
    let Some(t) = Md::with_tools() else { return };
    let cc = |name: &str, source: &str| t.compile(&["clang", "-target", "armv7-apple-ios9"], name, source, &["-O1"]);
    let a = cc("a.c", "extern int ext1; int ext2 = 2; int g1(void) { return ext1; }\n");
    let b = cc("b.c", "extern int ext2; int ext1 = 1; int g1(void);\nint main(void) { return g1() + ext2; }\n");
    let base = ["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
    let partial = t.link_to_ok("part.o", &[&a], &[&["-r"], &base[..]].concat());
    let stub = system_stub(&t, "dyld_stub_binder");
    t.link_to_ok("app", &[&partial, &b, &stub], &base);
}

/// An address just past its section (`&array[N]`) or before it is, by
/// address alone, in the object's next or previous section. Such a pointer
/// and `movw`/`movt` pair went wherever that one was placed, and took the
/// Thumb bit of its code.
#[test]
fn armv7_addresses_at_section_edges_stay_with_their_section() {
    let Some(t) = Md::with_tools() else { return };
    let source = "\
.syntax unified
.section __TEXT,__text,regular,pure_instructions
.p2align 2
.globl _main
_main:
 movw r0, :lower16:(_array+8)
 movt r0, :upper16:(_array+8)
 movw r0, :lower16:(_array-4)
 movt r0, :upper16:(_array-4)
 bx lr
.section __DATA,__array
.p2align 2
_array: .long 5, 5
Lend:
.section __TEXT,__after,regular,pure_instructions
.p2align 2
.thumb
.thumb_func _after
_after: bx lr
 nop
.section __DATA,__ends
.p2align 2
.long Lend
";
    let input = t.cc_for("armv7-apple-ios9", "edges.s", source);
    let base = ["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
    let partial = t.link_to_ok("partial.o", &[&input], &[&["-r"], &base[..]].concat());
    for (name, input) in [("app", &input), ("from-partial", &partial)] {
        let exe = t.link_to_ok(name, &[input], &[&["-static", "-e", "_main"], &base[..]].concat());
        let bytes = std::fs::read(&exe).unwrap();
        let (array, _) = section(&bytes, "__array");
        assert_eq!(word(section(&bytes, "__ends").1, 0), array + 8, "{name}");
        let code = section(&bytes, "__text").1;
        let half = |at: usize| (word(code, at) >> 4 & 0xf000) | (word(code, at) & 0xfff);
        let pair = |at: usize| half(at + 4) << 16 | half(at);
        assert_eq!((pair(0), pair(8)), (array + 8, array - 4), "{name}");
    }
}

/// A pointer to a Thumb function holds the Thumb bit of its own object's
/// copy. `-r` left the bit there when it kept another object's ARM copy of
/// the weak function, and the final link added it to the ARM address: calls
/// through the pointer ran ARM code as Thumb.
#[test]
fn partial_link_drops_the_thumb_bit_of_a_losing_weak_copy() {
    let Some(t) = Md::with_tools() else { return };
    let weak = |mode: &str| {
        format!(
            ".syntax unified\n.section __TEXT,__text,regular,pure_instructions\n.p2align 2\n.globl _f\n\
             .weak_definition _f\n{mode}\n_f: bx lr\n"
        )
    };
    let uses = "\
.p2align 2
.thumb
.globl _main
.thumb_func _main
_main:
 movw r0, :lower16:_f
 movt r0, :upper16:_f
 bx lr
.section __DATA,__ptrs
.p2align 2
.long _f
.subsections_via_symbols
";
    let arm = t.cc_for("armv7-apple-ios9", "arm.s", &(weak(".arm") + ".subsections_via_symbols\n"));
    let (arm, thumb_source) = (arm.as_path(), weak(".thumb\n.thumb_func _f") + uses);
    let thumb = t.cc_for("armv7-apple-ios9", "thumb.s", &thumb_source);
    let thumb = thumb.as_path();
    let base = ["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
    for (order, inputs, bit) in [("arm", [arm, thumb], 0), ("thumb", [thumb, arm], 1)] {
        let partial = t.link_to_ok(&format!("{order}-first.o"), &inputs, &[&["-r"], &base[..]].concat());
        for (name, inputs) in [("direct", &inputs[..]), ("from-partial", &[partial.as_path()])] {
            let exe = t.link_to_ok(name, inputs, &[&["-static", "-e", "_main"], &base[..]].concat());
            let symbols = objdump(&["--macho", "--syms"], &exe);
            let line = symbols.lines().find(|line| line.ends_with(" _f")).unwrap();
            let address = u32::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap();
            let bytes = std::fs::read(&exe).unwrap();
            assert_eq!(word(section(&bytes, "__ptrs").1, 0), address | bit, "{order} first, {name}");
            let main = symbols.lines().find(|line| line.ends_with(" _main")).unwrap();
            let main = u32::from_str_radix(main.split_whitespace().next().unwrap(), 16).unwrap();
            let (start, code) = section(&bytes, "__text");
            let low = word(code, (main - start) as usize);
            assert_eq!(low >> 16 & 0xff, (address | bit) & 0xff, "{order} first, {name}: movw");
        }
    }
}

/// A tail jump (`b`, `b.w`) or a conditional ARM call cannot switch between
/// ARM and Thumb code. One to the other kind of function in the same image
/// goes through a veneer, shared by that function's callers in an object
/// and leaving LR alone. These links used to be refused.
#[test]
fn local_branches_between_arm_and_thumb_code_use_veneers() {
    let Some(t) = Md::with_tools() else { return };
    let source = "\
.syntax unified
.section __TEXT,__text,regular,pure_instructions
.p2align 2
.arm
.globl _arm_fn
_arm_fn: bx lr
_arm_local: bx lr
.globl _from_arm
_from_arm:
 blne _thumb_fn
 b _thumb_fn
 b _arm_fn
.p2align 2
.thumb
.globl _thumb_fn
.thumb_func _thumb_fn
_thumb_fn: bx lr
 nop
.globl _from_thumb
.thumb_func _from_thumb
_from_thumb:
 b.w _arm_fn
 b.w _arm_local
 b.w _arm_fn
 b.w _thumb_fn
.subsections_via_symbols
";
    let input = t.cc_for("armv7-apple-ios9", "modes.s", source);
    let base = ["-arch", "armv7", "-platform_version", "ios", "9.0", "9.0"];
    let partial = t.link_to_ok("partial.o", &[&input], &[&["-r"], &base[..]].concat());
    for (name, input) in [("app", &input), ("from-partial", &partial)] {
        let exe = t.link_to_ok(name, &[input], &[&["-static", "-e", "_from_arm"], &base[..]].concat());
        let symbols = objdump(&["--macho", "--syms"], &exe);
        let address = |symbol: &str| {
            let line = symbols.lines().find(|line| line.ends_with(symbol)).unwrap_or_else(|| panic!("{symbols}"));
            u32::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
        };
        let bytes = std::fs::read(&exe).unwrap();
        let (text, code) = section(&bytes, "__text");
        let (base, veneers) = section(&bytes, "__thumb_thunks");
        assert_eq!(veneers.len(), 16 + 8 + 8, "{name}: one veneer each for three targets");

        let arm_target = |start: u32, word: u32, at: u32| (start + at + 8).wrapping_add_signed((word << 8) as i32 >> 6);
        let from_arm = address(" _from_arm") - text;
        let arm_branch = |at: u32| {
            let word = word(code, (from_arm + at) as usize);
            (word >> 24, arm_target(text, word, from_arm + at))
        };
        let (call, jump) = (arm_branch(0), arm_branch(4));
        assert_eq!((call.0, jump.0), (0x1b, 0xea), "{name}: blne and b stay themselves");
        assert_eq!(call.1, jump.1, "{name}: one veneer for both");
        assert_eq!(arm_branch(8), (0xea, address(" _arm_fn")), "{name}: no veneer within a mode");
        let at = (call.1 - base) as usize;
        let half = |at: usize| (word(veneers, at) >> 4 & 0xf000) | (word(veneers, at) & 0xfff);
        assert_eq!([word(veneers, at) >> 20, word(veneers, at + 4) >> 20], [0xe30, 0xe34], "{name}: movw, movt");
        assert_eq!([word(veneers, at + 8), word(veneers, at + 12)], [0xe08f_c00c, 0xe12f_ff1c], "{name}: add, bx");
        let target = (call.1 + 16).wrapping_add(half(at + 4) << 16 | half(at));
        assert_eq!(target, address(" _thumb_fn") | 1, "{name}");

        let from_thumb = address(" _from_thumb") - text;
        let thumb_branch = |at: u32| {
            let word = word(code, (from_thumb + at) as usize);
            assert_eq!(word & 0xd000_f800, 0x9000_f000, "{name}: b.w stays itself");
            // These branches are short: the immediate's low 22 bits hold them.
            let low = (word & 0x3ff) << 12 | (word >> 16 & 0x7ff) << 1;
            (text + from_thumb + at + 4).wrapping_add_signed((low << 10) as i32 >> 10)
        };
        let (global, local) = (thumb_branch(0), thumb_branch(4));
        assert_eq!(thumb_branch(8), global, "{name}: one veneer for both");
        assert_eq!(thumb_branch(12), address(" _thumb_fn"), "{name}: no veneer within a mode");
        for (veneer, target) in [(global, " _arm_fn"), (local, " _arm_local")] {
            let at = veneer - base;
            assert_eq!(word(veneers, at as usize), 0xbf00_4778, "{name}: bx pc; nop");
            let jump = word(veneers, at as usize + 4);
            assert_eq!((jump >> 24, arm_target(base, jump, at + 4)), (0xea, address(target)), "{name}");
        }
    }
}
