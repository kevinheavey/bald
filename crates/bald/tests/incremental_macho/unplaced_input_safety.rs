#![cfg(unix)]

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::image::section;
use bald_test_support_macho::macho::have_arm64_clang;
use std::path::Path;
use std::process::{Command, Output};

struct Project(tempfile::TempDir);

fn tools() -> bool {
    static AVAILABLE: bald_par::Once<bool> = bald_par::Once::new();
    let available = *AVAILABLE.get_or_init(have_arm64_clang);
    if !available {
        eprintln!("skipping: clang cannot assemble arm64 Mach-O");
    }
    available
}

impl Project {
    fn new() -> Self {
        let temp = tempfile::tempdir().unwrap();
        std::fs::create_dir(temp.path().join("fresh")).unwrap();
        Self(temp)
    }

    fn path(&self) -> &Path {
        self.0.path()
    }

    fn compile(&self, name: &str, source: &str) {
        std::fs::write(self.path().join(format!("{name}.s")), source).unwrap();
        success(
            &Command::new("clang")
                .current_dir(self.path())
                .args(["-target", "arm64-apple-macos11", "-c", &format!("{name}.s"), "-o", &format!("{name}.o")])
                .output()
                .unwrap(),
        );
    }

    fn link(&self, objects: &[&str], incremental: bool, fresh: bool) -> Output {
        bald_test_support_incremental::macho_library(self.path(), "/test/safety.dylib", objects, incremental, fresh)
    }

    fn agrees(&self, objects: &[&str], incremental: bool) -> String {
        let output = self.link(objects, incremental, false);
        success(&output);
        success(&self.link(objects, incremental, true));
        let cached = std::fs::read(self.path().join("out")).unwrap();
        let fresh = std::fs::read(self.path().join("fresh/out")).unwrap();
        if incremental {
            // Re-placement can retain different LINKEDIT symbol/string slots.
            // Compare the current executable, data and generated table bytes.
            for name in ["__text", "__data", "__unwind_info", "__objc_imageinfo"] {
                let payload = |bytes: &[u8]| {
                    section(bytes, name).map(|s| bytes[s.file_offset as usize..][..s.size as usize].to_vec())
                };
                assert!(payload(&cached) == payload(&fresh), "{name}: {}", String::from_utf8_lossy(&output.stderr));
            }
        } else {
            assert!(cached == fresh, "{}", String::from_utf8_lossy(&output.stderr));
        }
        String::from_utf8(output.stderr).unwrap()
    }
}

fn success(output: &Output) {
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

fn unwind(encoding: u32, value: u32) -> String {
    format!(
        ".text\n.globl _foo\n_foo: mov w0, #{value}\nret\n\
         .section __LD,__compact_unwind,regular,debug\n\
         .quad _foo\n.long 8\n.long {encoding}\n.quad 0\n.quad 0\n"
    )
}

#[test]
fn compact_unwind_edits_refresh_generated_tables() {
    skip_unless!(tools());
    for incremental in [false, true] {
        let t = Project::new();
        for encoding in [0x0200_0000, 0x0400_0000, 0x0200_0000] {
            t.compile("a", &unwind(encoding, 42));
            t.agrees(&["a.o"], incremental);
        }
        // Unchanged metadata must keep ordinary body edits patchable.
        t.compile("a", &unwind(0x0200_0000, 43));
        let stats = t.agrees(&["a.o"], incremental);
        assert!(stats.contains("patch-link"), "{stats}");
    }
}

#[test]
fn compact_unwind_edits_do_not_hide_current_errors() {
    skip_unless!(tools());
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("a", &unwind(0x0200_0000, 42));
        t.agrees(&["a.o"], incremental);
        // DWARF mode requires an FDE that this object does not supply.
        t.compile("a", &unwind(0x0300_0000, 42));
        for fresh in [false, true] {
            let output = t.link(&["a.o"], incremental, fresh);
            assert!(!output.status.success(), "cached link hid invalid unwind metadata");
            assert!(String::from_utf8_lossy(&output.stderr).contains("no __eh_frame FDE"));
        }
    }
}

#[test]
fn coalesced_objc_records_refresh_flags_and_validate_swift_versions() {
    skip_unless!(tools());
    let source = |flags| format!(".section __DATA,__objc_imageinfo,regular,no_dead_strip\n.long 0\n.long {flags}\n");
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("a", &source(0x640));
        for flags in [0x640, 0x600, 0x640] {
            t.compile("b", &source(flags));
            t.agrees(&["a.o", "b.o"], incremental);
            let bytes = bald_test_support_incremental::read_output(t.path().join("out")).unwrap();
            let info = section(&bytes, "__objc_imageinfo").unwrap();
            assert_eq!(Le::get_at::<u32>(&bytes, info.file_offset as usize + 4), flags);
        }
        t.compile("b", &source(0x740));
        for fresh in [false, true] {
            let output = t.link(&["a.o", "b.o"], incremental, fresh);
            assert!(!output.status.success(), "cached link hid incompatible Swift ABIs");
            assert!(String::from_utf8_lossy(&output.stderr).contains("Swift version mismatch"));
        }
    }
}

#[test]
fn repeated_objects_update_every_contribution() {
    skip_unless!(tools());
    for incremental in [false, true] {
        let t = Project::new();
        for value in [42u64, 43, 44] {
            t.compile("a", &format!(".data\n.quad {value}\n"));
            t.agrees(&["a.o", "a.o"], incremental);
            let bytes = bald_test_support_incremental::read_output(t.path().join("out")).unwrap();
            let data = section(&bytes, "__data").unwrap();
            let start = data.file_offset as usize;
            for offset in [0, 8] {
                assert_eq!(&bytes[start + offset..start + offset + 8], &value.to_le_bytes());
            }
            let null = t.link(&["a.o", "a.o"], incremental, false);
            success(&null);
            assert!(String::from_utf8_lossy(&null.stderr).contains("null-link"));
        }
    }
}

/// A zero-fill size near the address space's end must not wrap round into
/// the room a patch has left, over the data that follows.
#[test]
fn a_huge_zerofill_size_does_not_wrap_into_the_free_room() {
    skip_unless!(tools());
    let t = Project::new();
    t.compile("a", ".text\n.globl _f\n_f: ret\n.zerofill __DATA,__bss,_room,16,2\n.subsections_via_symbols\n");
    let path = t.path().join("a.o");
    let object = std::fs::read(&path).unwrap();
    for incremental in [false, true] {
        std::fs::write(&path, &object).unwrap();
        t.agrees(&["a.o"], incremental);
        let mut huge = object.clone();
        // `section_64.size` follows the two 16-byte names and the address.
        let name = huge.windows(16).position(|bytes| bytes == b"__bss\0\0\0\0\0\0\0\0\0\0\0").unwrap();
        huge[name + 44..name + 48].copy_from_slice(&u32::MAX.to_le_bytes());
        std::fs::write(&path, huge).unwrap();
        let output = t.link(&["a.o"], incremental, false);
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!error.contains("panicked") && !error.contains("patch-link"), "{error}");
        if output.status.success() {
            let bytes = std::fs::read(t.path().join("out")).unwrap();
            assert!(section(&bytes, "__bss").unwrap().size >= u64::from(u32::MAX) << 32, "{error}");
        }
    }
}

/// Archive members that share a name are told apart: `ar q` appends an
/// updated object after the one a link still takes, and CMake names members
/// by their sources' base names.
#[test]
fn archive_members_of_one_name_are_patched_apart() {
    skip_unless!(tools());
    let function = |name: &str, value: u32| {
        format!(".text\n.globl {name}\n.p2align 2\n{name}: mov w0, #{value}\nret\n.subsections_via_symbols\n")
    };
    // The second member defines the first one's function, and is left out,
    // or its own, and both are linked.
    for (second, linked) in [("_f", false), ("_g", true)] {
        for incremental in [false, true] {
            let t = Project::new();
            let archive = |values: [u32; 2]| {
                let mut members = Vec::new();
                for (dir, name, value) in [("one", "_f", values[0]), ("two", second, values[1])] {
                    std::fs::create_dir_all(t.path().join(dir)).unwrap();
                    t.compile(&format!("{dir}/x"), &function(name, value));
                    members.push(format!("{dir}/x.o"));
                }
                let _ = std::fs::remove_file(t.path().join("libx.a"));
                let mut command = bald_test_support_macho::macho::llvm_tool("llvm-ar");
                success(&command.current_dir(t.path()).args(["qcs", "libx.a"]).args(members).output().unwrap());
            };
            let user = |start: &str| {
                let more = if linked { "bl _g\n" } else { "" };
                t.compile("a", &format!(".text\n.globl _a\n_a: {start}\nbl _f\n{more}ret\n"));
            };
            user("mov w1, #1");
            archive([10, 20]);
            t.agrees(&["a.o", "libx.a"], incremental);
            for values in [[10, 21], [11, 21], [12, 22]] {
                archive(values);
                let stats = t.agrees(&["a.o", "libx.a"], incremental);
                assert!(stats.contains("patch-link"), "{second} {values:?}: {stats}");
            }
            // Nor do they keep another object from being placed anew.
            if incremental {
                user("nop\nnop\nnop");
                let output = t.link(&["a.o", "libx.a"], incremental, false);
                success(&output);
                let stats = String::from_utf8_lossy(&output.stderr);
                assert!(stats.contains("patch-link"), "{second}: {stats}");
            }
        }
    }
}

/// A definition that moves from an object before an archive to one after it
/// leaves its name undefined where the archive is read, whose member then
/// defines it.
#[test]
fn a_definition_moved_past_an_archive_selects_its_member() {
    skip_unless!(tools());
    let define = |name: &str, value: u32| {
        format!(".globl {name}\n.weak_definition {name}\n.p2align 2\n{name}: mov w0, #{value}\nret\n")
    };
    let object = |body: &str| format!(".text\n{body}.subsections_via_symbols\n");
    for incremental in [false, true] {
        let t = Project::new();
        t.compile("a", &object(".globl _a\n.p2align 2\n_a: bl _f\nbl _b\nbl _c\nret\n"));
        t.compile("x", &object(&define("_f", 3)));
        let mut command = bald_test_support_macho::macho::llvm_tool("llvm-ar");
        success(&command.current_dir(t.path()).args(["rcs", "libx.a", "x.o"]).output().unwrap());
        let (b, c, f) = (define("_b", 1), define("_c", 2), define("_f", 4));
        t.compile("b", &object(&format!("{b}{f}")));
        t.compile("c", &object(&c));
        for inputs in [["a.o", "b.o", "libx.a", "c.o"], ["a.o", "b.o", "c.o", "libx.a"]] {
            t.compile("b", &object(&format!("{b}{f}")));
            t.compile("c", &object(&c));
            t.agrees(&inputs, incremental);
            t.compile("b", &object(&b));
            t.compile("c", &object(&format!("{c}{f}")));
            if inputs[2] == "libx.a" {
                t.agrees(&inputs, incremental);
            } else if incremental {
                // Still before the archive, it patches.
                let output = t.link(&inputs, incremental, false);
                success(&output);
                let stats = String::from_utf8_lossy(&output.stderr);
                assert!(stats.contains("patch-link"), "{stats}");
            }
        }
    }
}

/// A reference loads the first member that defines its name, though a later
/// strong definition then wins: what a link loads can depend on a weak or
/// tentative copy that lost.
#[test]
fn copies_that_lost_decide_what_archives_load() {
    skip_unless!(tools());
    let object = |body: &str| format!("{body}.subsections_via_symbols\n");
    let code = |name: &str| format!(".text\n.globl {name}\n.p2align 2\n{name}: ret\n");
    let data = ".data\n.globl _x\n.p2align 3\n_x: .quad 1\n";
    let weak = ".data\n.globl _x\n.weak_definition _x\n.p2align 3\n_x: .quad 2\n";
    for copy in [weak, ".comm _x,8,3\n"] {
        for incremental in [false, true] {
            let t = Project::new();
            let archive = |body: &str| {
                t.compile("x", &object(&format!("{}{body}", code("_own"))));
                let mut command = bald_test_support_macho::macho::llvm_tool("llvm-ar");
                success(&command.current_dir(t.path()).args(["rcs", "libx.a", "x.o"]).output().unwrap());
            };
            t.compile("a", &object(&format!("{}.data\n.p2align 3\n.quad _x\n", code("_a"))));
            t.compile("c", &object(&format!("{}{data}", code("_c"))));
            // The member's own copy goes: nothing loads it.
            let inputs = ["a.o", "libx.a", "c.o"];
            archive(copy);
            t.agrees(&inputs, incremental);
            archive("");
            t.agrees(&inputs, incremental);
            // An object's copy, which kept a member out, goes: the member
            // then defines the name a second time.
            let inputs = ["a.o", "b.o", "libx.a", "c.o"];
            archive(data);
            t.compile("b", &object(&format!("{}{copy}", code("_b"))));
            t.agrees(&inputs, incremental);
            t.compile("b", &object(&code("_b")));
            for fresh in [false, true] {
                assert!(!t.link(&inputs, incremental, fresh).status.success());
            }
        }
    }
}

/// Other objects read a variable where it was. A function that takes its
/// name leaves no branch there.
#[test]
fn a_variable_that_becomes_a_function_leaves_no_thunk() {
    skip_unless!(tools());
    let head = ".text\n.globl _b\n.p2align 2\n_b: ret\n";
    for variable in [".globl _x\n.zerofill __DATA,__bss,_x,16,3\n", ".data\n.globl _x\n.p2align 3\n_x: .quad 1, 2\n"] {
        let t = Project::new();
        t.compile(
            "a",
            ".text\n.globl _a\n.p2align 2\n_a: adrp x0, _x@GOTPAGE\nldr x0, [x0, _x@GOTPAGEOFF]\nret\n\
             .data\n.p2align 3\n.quad _x\n.subsections_via_symbols\n",
        );
        t.compile("b", &format!("{head}{variable}.subsections_via_symbols\n"));
        t.agrees(&["a.o", "b.o"], true);
        t.compile("b", &format!("{head}.globl _x\n.p2align 2\n_x: mov w0, #1\nret\n.subsections_via_symbols\n"));
        t.agrees(&["a.o", "b.o"], true);
    }
}

/// A common loads no archive member whose definition is a function's, but a
/// reference read before it does.
#[test]
fn a_new_reference_to_a_common_selects_an_archive_member() {
    skip_unless!(tools());
    let object = |body: &str| format!("{body}.subsections_via_symbols\n");
    let code = |name: &str| format!(".text\n.globl {name}\n.p2align 2\n{name}: ret\n");
    let common = ".comm _x,8,3\n";
    let reference = ".data\n.p2align 3\n.quad _x\n";
    for before in [reference.replace("_x", "_c"), format!("{common}{}", reference.replace("_x", "_c"))] {
        let t = Project::new();
        t.compile("x", &object(&format!("{}{}", code("_x"), code("_own"))));
        let mut command = bald_test_support_macho::macho::llvm_tool("llvm-ar");
        success(&command.current_dir(t.path()).args(["rcs", "libx.a", "x.o"]).output().unwrap());
        t.compile("c", &object(&format!("{}{common}", code("_c"))));
        for body in [&before, reference, &before] {
            t.compile("b", &object(&format!("{}{body}", code("_b"))));
            t.agrees(&["b.o", "libx.a", "c.o"], true);
        }
    }
}

/// For a name with only a common, a full link asks the first member of an
/// archive that defines it, and loads that one if its definition is data. A
/// member that no longer has a common of the name, or is gone, uncovers the next.
#[test]
fn a_common_asks_the_next_member_when_the_first_drops_its_name() {
    skip_unless!(tools());
    let object = |body: &str| format!("{body}.subsections_via_symbols\n");
    let code = |name: &str| format!(".text\n.globl {name}\n.p2align 2\n{name}: ret\n");
    let t = Project::new();
    t.compile("a", &object(&format!("{}.comm _x,8,3\n.data\n.p2align 3\n.quad _x\n", code("_a"))));
    t.compile("data", &object(&format!("{}.data\n.globl _x\n.p2align 3\n_x: .quad 7\n", code("_d"))));
    for gone in [false, true] {
        for common in [".comm _x,8,3\n", "", ".comm _x,8,3\n"] {
            t.compile("first", &object(&format!("{}{common}", code("_f"))));
            let _ = std::fs::remove_file(t.path().join("libx.a"));
            let members: &[&str] = if gone && common.is_empty() { &["data.o"] } else { &["first.o", "data.o"] };
            let mut command = bald_test_support_macho::macho::llvm_tool("llvm-ar");
            success(&command.current_dir(t.path()).args(["rcs", "libx.a"]).args(members).output().unwrap());
            t.agrees(&["a.o", "libx.a"], true);
        }
    }
}
