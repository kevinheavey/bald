//! SDK-independent regressions for final links and archive selection.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::elf_core::default_cache_dir;
use bald_test_support_macho::image::{read_at_vmaddr, section};
use bald_test_support_macho::macho::{Md, assert_success, objdump, sym_addr};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn link(t: &Md, name: &str, arch: &str, objects: &[&Path], flags: &[&str]) -> (PathBuf, Output) {
    let image = t.path(name);
    let output = Command::new(env!("CARGO_BIN_EXE_bald-macho"))
        .args(["--no-fork", "-arch", arch, "-platform_version", "macos", "11", "11"])
        .args(flags)
        .arg("-o")
        .arg(&image)
        .args(objects)
        .output()
        .unwrap();
    (image, output)
}

fn linked(t: &Md, name: &str, arch: &str, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let (image, output) = link(t, name, arch, objects, flags);
    assert_success(&output, name);
    image
}

fn pointer(image: &Path, symbol: &str, offset: u64) -> u64 {
    let bytes = std::fs::read(image).unwrap();
    Le::get_at::<u64>(&read_at_vmaddr(&bytes, sym_addr(image, symbol) + offset, 8).unwrap(), 0)
}

/// `inside` is one byte into `XYZ`, wherever that went, and `end` is still
/// the end of `abcdefg` at `base`, although `XYZ` follows it in the object.
/// With `folded`, `padding` follows the copy of `abcdefg` that was kept.
fn assert_strings(image: &Path, base: u64, inside: u64, end: u64, folded: bool) {
    let bytes = std::fs::read(image).unwrap();
    let string = |address: u64, expected: &[u8]| {
        assert_eq!(read_at_vmaddr(&bytes, address, expected.len()).as_deref(), Some(expected));
    };
    string(base, b"abcdefg\0");
    string(inside - 1, b"XYZ\0");
    assert_eq!(end, base + 8);
    if folded {
        string(end, b"padding\0");
    }
}

#[test]
fn local_constant_after_a_weak_definition_keeps_its_own_data() {
    let Some(t) = Md::with_tools() else { return };
    let target = "arm64-apple-macos11";
    let winner = t.cc_for(
        target,
        "winner.s",
        ".text\n.globl _main\n_main: ret\n.section __DATA,__const\n\
         .globl _weak_value\n.weak_definition _weak_value\n_weak_value: .quad 1\n.quad 2\n.subsections_via_symbols\n",
    );
    let local = t.cc_for(
        target,
        "local.s",
        ".section __DATA,__const\n.globl _weak_value\n.weak_definition _weak_value\n_weak_value: .quad 1\n\
         l_payload: .quad 42\n.data\n.globl _ptr\n_ptr: .quad l_payload\n.subsections_via_symbols\n",
    );
    let image =
        linked(&t, "local-constant", "arm64", &[&winner, &local], &["-static", "-e", "_main", "--no-incremental"]);
    let bytes = std::fs::read(&image).unwrap();
    let payload = read_at_vmaddr(&bytes, pointer(&image, "_ptr", 0), 8).unwrap();
    assert_eq!(Le::get_at::<u64>(&payload, 0), 42);
}

#[test]
fn arm64e_final_images_advertise_the_versioned_userland_abi() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc_for("arm64e-apple-macos11", "pac.s", ".text\n.globl _main\n.p2align 2\n_main: ret\n");
    for flags in [&["-static", "-e", "_main"][..], &["-dylib"], &["-bundle"]] {
        let image = linked(&t, "pac", "arm64e", &[&object], flags);
        let bytes = std::fs::read(image).unwrap();
        let subtype = i32::from_le_bytes(bytes[8..12].try_into().unwrap());
        assert_eq!(subtype as u32, 0x8100_0002);
    }
}

fn prefix(t: &Md, arch: &str) -> PathBuf {
    t.cc_for(arch, "prefix.s", ".cstring\n.asciz \"abcdefg\"\n.asciz \"padding\"\n.subsections_via_symbols\n")
}

#[test]
fn x86_pointer_addends_keep_and_address_displaced_literals() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc_for("x86_64-apple-macos11", "pointer.s", ".text\n.globl _main\n_main: movq _ptr(%rip),%rax\nret\n.data\n.globl _ptr\n_ptr: .quad l_base, l_base+9, l_base+8\n.cstring\nl_base: .asciz \"abcdefg\"\n.asciz \"XYZ\"\n.subsections_via_symbols\n");
    let check = |image: &Path, folded: bool| {
        let [base, inside, end] = [0, 8, 16].map(|offset| pointer(image, "_ptr", offset));
        assert_strings(image, base, inside, end, folded);
    };
    for flags in [
        &["-dylib", "-dead_strip", "-no_fixup_chains"][..],
        &["-static", "-e", "_main", "--incremental", "-dead_strip"],
    ] {
        check(&linked(&t, "pointer", "x86_64", &[&object], flags), false);
    }
    let prefix = prefix(&t, "x86_64-apple-macos11");
    let flags = ["-dylib", "--deduplicate-strings", "-no_fixup_chains"];
    check(&linked(&t, "folded-pointer", "x86_64", &[&prefix, &object], &flags), true);
}

#[test]
fn x86_pc_relative_addends_follow_reordered_literal_atoms() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc_for("x86_64-apple-macos11", "address.s", ".text\n.globl _main\n_main: leaq l_base(%rip),%rax\nleaq l_base+9(%rip),%rax\nleaq l_base+8(%rip),%rax\nret\n.cstring\nl_base: .asciz \"abcdefg\"\n.asciz \"XYZ\"\n.subsections_via_symbols\n");
    let prefix = prefix(&t, "x86_64-apple-macos11");
    for (name, objects, flags) in [
        ("address", vec![object.as_path()], vec!["-static", "-e", "_main", "--incremental", "-dead_strip"]),
        ("folded-address", vec![prefix.as_path(), object.as_path()], vec!["-dylib", "--deduplicate-strings"]),
    ] {
        let image = linked(&t, name, "x86_64", &objects, &flags);
        let bytes = std::fs::read(&image).unwrap();
        let [base, inside, end] = [0, 7, 14].map(|offset| {
            let pc = sym_addr(&image, "_main") + offset;
            let code = read_at_vmaddr(&bytes, pc, 7).unwrap();
            let disp = i32::from_le_bytes(code[3..7].try_into().unwrap());
            (pc + 7).wrapping_add_signed(i64::from(disp))
        });
        assert_strings(&image, base, inside, end, objects.len() == 2);
    }
}

#[test]
fn authenticated_pointer_addends_retain_their_literal() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc_for("arm64e-apple-macos11", "auth.s", ".text\n.globl _main\n_main: ret\n.cstring\nl_base: .asciz \"abcdefg\"\n.asciz \"XYZ\"\n.data\n.globl _ptr\n_ptr: .quad l_base@AUTH(ia,0), (l_base+9)@AUTH(ia,0), (l_base+8)@AUTH(ia,0)\n.subsections_via_symbols\n");
    // Older cross assemblers accept @AUTH but emit an ordinary UNSIGNED
    // relocation. Encode the documented signing relocation explicitly so
    // this fixture always exercises authentication rather than a plain pointer.
    let mut input = std::fs::read(&object).unwrap();
    let data = section(&input, "__data").unwrap();
    assert_eq!(data.nreloc, 3);
    for index in 0..3 {
        let at = data.reloff as usize + 8 * index + 4;
        let info = Le::get_at::<u32>(&input, at);
        input[at..at + 4].copy_from_slice(&((info & 0x0fff_ffff) | (11 << 28)).to_le_bytes());
    }
    std::fs::write(&object, input).unwrap();
    let check = |image: &Path, folded: bool| {
        let [base, inside, end] = [0, 8, 16].map(|offset| {
            let field = pointer(image, "_ptr", offset);
            assert_ne!(field >> 63, 0, "lost authentication");
            field & u64::from(u32::MAX)
        });
        assert_strings(image, base, inside, end, folded);
    };
    let flags = ["-dylib", "-fixup_chains", "-platform_version", "macos", "13", "13"];
    check(&linked(&t, "auth", "arm64e", &[&object], &[&flags[..], &["-dead_strip"]].concat()), false);
    let prefix = prefix(&t, "arm64e-apple-macos11");
    let flags = [&flags[..], &["--deduplicate-strings"]].concat();
    check(&linked(&t, "folded-auth", "arm64e", &[&prefix, &object], &flags), true);
}

#[test]
fn got_references_to_local_absolute_symbols_preserve_distinct_constant_addresses() {
    let Some(t) = Md::with_tools() else { return };
    let objects: Vec<_> = [42, 77]
        .into_iter()
        .enumerate()
        .map(|(i, value)| {
            t.cc_for(
                "x86_64-apple-macos11",
                &format!("abs{i}.s"),
                &format!(".text\n.globl _get{i}\n_get{i}: movq l_abs@GOTPCREL(%rip),%rax\nret\nl_abs = {value}\n"),
            )
        })
        .collect();
    let image = linked(&t, "absolute", "x86_64", &[&objects[0], &objects[1]], &["-dylib", "-no_fixup_chains"]);
    let bytes = std::fs::read(&image).unwrap();
    for (i, value) in [42, 77].into_iter().enumerate() {
        let pc = sym_addr(&image, &format!("_get{i}"));
        let code = read_at_vmaddr(&bytes, pc, 7).unwrap();
        let disp = i32::from_le_bytes(code[3..7].try_into().unwrap());
        // LEA would add the runtime slide to an absolute value. Keep an
        // unrebased constant slot, as an absolute GOT reference requires.
        assert_eq!(&code[..3], &[0x48, 0x8b, 0x05], "absolute GOT loads must retain their constant slot");
        let slot = (pc + 7).wrapping_add_signed(i64::from(disp));
        assert_eq!(Le::get_at::<u64>(&read_at_vmaddr(&bytes, slot, 8).unwrap(), 0), value);
    }
    assert!(!objdump(&["--macho", "--rebase"], &image).contains("pointer"));
}

#[test]
fn object_indirect_aliases_resolve_and_export_the_target() {
    let Some(t) = Md::with_tools() else { return };
    let alias = t.cc("alias.s", ".globl _alias\n_alias = _target\n.private_extern _hidden\n_hidden = _target\n");
    let target = t.cc("target.s", ".text\n.globl _target\n_target: ret\n");
    let user = t.cc("user.s", ".text\n.globl _main\n_main: b _alias\n");
    let image = linked(&t, "alias", "arm64", &[&alias, &target, &user], &["-dylib", "-dead_strip"]);
    assert_eq!(sym_addr(&image, "_alias"), sym_addr(&image, "_target"));
    let exports = objdump(&["--macho", "--exports-trie"], &image);
    assert!(exports.contains("_alias"));
    assert!(!exports.contains("_hidden"));
}

/// Which of two weak copies Apple's linkers (ld-1230.1 and its ld_classic) and
/// ld64.lld (23.1) keep: for Apple's the more visible one, then the one at the
/// more aligned place, then the first, and for LLD always the first.
#[cfg(unix)]
#[test]
fn weak_copies_compete_as_in_the_linker_that_the_program_is_called() {
    use std::os::unix::process::CommandExt;
    let Some(t) = Md::with_tools() else { return };
    let (visible, hidden, automatic) =
        (".weak_definition _f\n", ".weak_definition _f\n.private_extern _f\n", ".weak_def_can_be_hidden _f\n");
    // What makes the copy weak, the alignment of its section, and its offset there, from the best to the worst.
    let copies = [
        (visible, 4, 0),
        (visible, 4, 8),
        (visible, 2, 0),
        (visible, 4, 4),
        (hidden, 4, 16),
        (hidden, 2, 0),
        (automatic, 4, 0),
        (automatic, 3, 4),
    ];
    // Those alike are as good.
    let rank = |index: usize| if index == 3 { 2 } else { index };
    for arch in ["arm64", "x86_64"] {
        let objects: Vec<_> = (copies.iter().enumerate())
            .map(|(index, (weak, align, offset))| {
                let before = if *offset == 0 { String::new() } else { format!("_g{index}: .space {offset}\n") };
                t.cc_for(
                    &format!("{arch}-apple-macos11"),
                    &format!("copy{index}.s"),
                    &format!(
                        ".section __TEXT,__const\n.p2align {align}\n{before}.globl _f\n{weak}_f: .long {index}\n\
                         .subsections_via_symbols\n"
                    ),
                )
            })
            .collect();
        let user = t.cc_for(
            &format!("{arch}-apple-macos11"),
            "user.s",
            ".data\n.globl _p\n.p2align 3\n_p: .quad _f\n.subsections_via_symbols\n",
        );
        for (first, second) in (0..copies.len()).flat_map(|a| (0..copies.len()).map(move |b| (a, b))) {
            if first == second {
                continue;
            }
            for program in ["ld64", "bald", "ld64.lld"] {
                let lld = program == "ld64.lld";
                let expected = if lld || rank(first) <= rank(second) { first } else { second };
                for mode in [&[][..], &["-dead_strip"], &["-r", "-keep_private_externs"]] {
                    let image = t.path("competing");
                    let link = |program: &str, options: &[&str], inputs: &[&Path], output: &Path| {
                        let result = Command::new(env!("CARGO_BIN_EXE_bald-macho"))
                            .arg0(program)
                            .args(["--no-fork", "-arch", arch, "-platform_version", "macos", "11", "11"])
                            .args(options)
                            .args(inputs)
                            .arg("-o")
                            .arg(output)
                            .output()
                            .unwrap();
                        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
                    };
                    let inputs = [&*user, &*objects[first], &*objects[second]];
                    if mode.contains(&"-r") {
                        let merged = t.path("merged.o");
                        link(program, mode, &inputs, &merged);
                        link(program, &["-dylib"], &[&*merged], &image);
                    } else {
                        link(program, &[&["-dylib"], mode].concat(), &inputs, &image);
                    }
                    let bytes = std::fs::read(&image).unwrap();
                    let kept = read_at_vmaddr(&bytes, sym_addr(&image, "_f"), 4).unwrap();
                    assert_eq!(kept, (expected as u32).to_le_bytes(), "{program} {arch} {mode:?} {first} {second}");
                    let public =
                        objdump(&["--macho", "--exports-trie"], &image).lines().any(|line| line.contains(" _f "));
                    assert_eq!(public, first.min(second) < 4, "{program} {arch} {mode:?} {first} {second}");
                }
            }
        }
    }
}

/// Who gives `_a` its meaning if an alias of `_t` in an object competes with
/// another definition, for Apple's linkers (ld-1167.5 and its ld_classic) and
/// for ld64.lld (18 and 23.1.7), in every order of the files.
#[cfg(unix)]
#[test]
fn object_aliases_compete_as_in_the_linker_that_the_program_is_called() {
    use std::os::unix::process::CommandExt;
    let Some(t) = Md::with_tools() else { return };
    let function = |name: &str, weak: &str| {
        t.cc(
            &format!("{name}{}.s", weak.len()),
            &format!(".text\n.globl {name}\n{weak}{name}: ret\n.subsections_via_symbols\n"),
        )
    };
    let weak = |name: &str| function(name, &format!(".weak_definition {name}\n"));
    let (strong_target, weak_target) = (function("_t", ""), weak("_t"));
    let (strong_other, weak_other) = (function("_a", ""), weak("_a"));
    let common = t.cc("common.s", ".comm _a,8,3\n");
    let alias = t.cc("alias.s", ".globl _a\n_a = _t\n");
    let again = t.cc("again.s", ".globl _a\n_a = _t\n.text\nnop\n");
    let user = t.cc("user.s", ".text\n.globl _main\n_main: b _a\n");
    // The target, what competes, and whether the name has the target's address with each linker, if it accepts this.
    let cases = [
        (&strong_target, &strong_other, None, None),
        (&weak_target, &strong_other, None, Some(false)),
        (&strong_target, &weak_other, Some(true), Some(true)),
        (&weak_target, &weak_other, Some(true), Some(false)),
        (&strong_target, &common, Some(true), Some(true)),
        (&weak_target, &common, Some(true), Some(true)),
        (&strong_target, &again, None, None),
        (&weak_target, &again, None, Some(true)),
    ];
    for (case, (target, other, apple, lld)) in cases.into_iter().enumerate() {
        for order in
            [[target, &alias, other], [other, target, &alias], [&alias, other, target], [other, &alias, target]]
        {
            for (program, expected) in [("ld64", apple), ("bald", apple), ("ld64.lld", lld)] {
                let image = t.path("competing");
                let output = Command::new(env!("CARGO_BIN_EXE_bald-macho"))
                    .arg0(program)
                    .args(["--no-fork", "-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib", "-o"])
                    .arg(&image)
                    .arg(&user)
                    .args(order)
                    .output()
                    .unwrap();
                let what = format!("case {case}, {order:?}, {program}: {}", String::from_utf8_lossy(&output.stderr));
                assert_eq!(output.status.success(), expected.is_some(), "{what}");
                if let Some(expected) = expected {
                    assert_eq!(sym_addr(&image, "_a") == sym_addr(&image, "_t"), expected, "{what}");
                } else {
                    assert!(what.contains("duplicate symbol"), "{what}");
                }
            }
        }
    }
}

#[test]
fn archive_indirect_aliases_select_the_alias_and_target_members() {
    let Some(t) = Md::with_tools() else { return };
    let alias = t.cc("alias.s", ".globl _alias\n_alias = _target\n");
    let target = t.cc("target.s", ".text\n.globl _target\n_target: ret\n");
    let user = t.cc("user.s", ".text\n.globl _main\n_main: b _alias\n");
    let archive = t.archive("aliases.a", &[&alias, &target]);
    let image = linked(&t, "archive", "arm64", &[&user, &archive], &["-dylib"]);
    assert_eq!(sym_addr(&image, "_alias"), sym_addr(&image, "_target"));
}

#[test]
fn every_tls_descriptor_section_gets_template_relative_offsets() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("tls.s", ".text\n.globl _main\n_main: ret\n.section __DATA,__thread_data,thread_local_regular\n_value: .quad 42\n.section __DATA,__thread_vars,thread_local_variables\n.globl _a\n_a: .quad 0,0,_value\n.section __DATA,__other_vars,thread_local_variables\n.globl _b\n_b: .quad 0,0,_value\n");
    let image = linked(&t, "tls", "arm64", &[&object], &["-dylib", "-no_fixup_chains"]);
    assert_eq!(pointer(&image, "_a", 16), 0);
    assert_eq!(pointer(&image, "_b", 16), 0);
}

fn stub(install: &str, arch: &str, symbols: &str, dependencies: &str) -> String {
    format!(
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\ninstall-name: {install}\n{dependencies}exports:\n  - targets: [ {arch}-macos ]\n    symbols: [ {symbols} ]\n...\n"
    )
}

#[test]
fn unrelated_inlined_stub_documents_cannot_satisfy_imports() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("user.s", ".data\n.globl _ptr\n_ptr: .quad _unrelated\n");
    let library = t.path("lib.tbd");
    std::fs::write(
        &library,
        stub("/private/root.dylib", "arm64", "_root", "") + &stub("/private/other.dylib", "arm64", "_unrelated", ""),
    )
    .unwrap();
    let (_, output) = link(&t, "unrelated", "arm64", &[&object, &library], &["-dylib"]);
    assert!(!output.status.success(), "bound a symbol the dependency does not export");
    assert!(String::from_utf8_lossy(&output.stderr).contains("_unrelated"));
}

#[test]
fn stub_architecture_is_checked_even_when_no_symbols_are_imported() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("main.s", ".text\n.globl _main\n_main: ret\n");
    let library = t.path("wrong.tbd");
    std::fs::write(&library, stub("/private/wrong.dylib", "x86_64", "_other", "")).unwrap();
    let (_, output) = link(&t, "wrong", "arm64", &[&object, &library], &["-dylib"]);
    assert!(!output.status.success(), "loaded a dependency with no matching architecture");
}

#[test]
fn direct_stub_exports_take_precedence_over_inlined_reexports() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("user.s", ".data\n.globl _ptr\n_ptr: .quad _foo\n");
    let root = t.path("root.tbd");
    let child = t.path("child.tbd");
    let child_text = stub("/usr/lib/libchild.dylib", "arm64", "_foo", "");
    std::fs::write(&child, &child_text).unwrap();
    std::fs::write(
        &root,
        stub(
            "/private/root.dylib",
            "arm64",
            "_root",
            "reexported-libraries:\n  - targets: [ arm64-macos ]\n    libraries: [ /usr/lib/libchild.dylib ]\n",
        ) + &child_text,
    )
    .unwrap();
    let image = linked(&t, "precedence", "arm64", &[&object, &root, &child], &["-dylib", "-no_fixup_chains"]);
    let binds = objdump(&["--macho", "--bind"], &image);
    let binding = binds.lines().find(|line| line.contains("_foo")).unwrap();
    assert!(binding.contains("child"), "{binds}");
}

#[test]
fn cached_x86_liveness_follows_implicit_addend_edits() {
    let Some(t) = Md::with_tools() else { return };
    // Into the second string, into the third one, and to the end of the first.
    for (addend, expected) in [(5, Some(b"YZ\0")), (9, Some(b"ef\0")), (4, None)] {
        let object = t.cc_for("x86_64-apple-macos11", "edit.s", &format!(".text\n.globl _main\n_main: movq _ptr(%rip),%rax\nret\n.data\n.globl _ptr\n_ptr: .quad l_base, l_base+{addend}\n.cstring\nl_base: .asciz \"abc\"\n.asciz \"XYZ\"\n.asciz \"def\"\n.subsections_via_symbols\n"));
        for name in ["cached", "scratch"] {
            if name == "scratch" {
                let _ = std::fs::remove_dir_all(default_cache_dir(&t.path("scratch")));
            }
            let image =
                linked(&t, name, "x86_64", &[&object], &["-static", "-e", "_main", "--incremental", "-dead_strip"]);
            let bytes = std::fs::read(&image).unwrap();
            let [base, address] = [0, 8].map(|offset| pointer(&image, "_ptr", offset));
            assert_eq!(read_at_vmaddr(&bytes, base, 4).as_deref(), Some(&b"abc\0"[..]));
            match expected {
                Some(expected) => assert_eq!(read_at_vmaddr(&bytes, address, 3).as_deref(), Some(&expected[..])),
                None => assert_eq!(address, base + 4),
            }
        }
    }
}

#[test]
fn an_indirect_target_without_an_undefined_nlist_is_a_stub_import() {
    let Some(t) = Md::with_tools() else { return };
    // An alias-only MH_OBJECT with LC_SYMTAB, and no separate N_UNDF target.
    let strings = b"\0_alias\0_target\0";
    let mut bytes: Vec<u8> = [0xfeedfacfu32, 0x0100000c, 0, 1, 1, 24, 0, 0, 2, 24, 56, 1, 72, strings.len() as u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    bytes.extend_from_slice(&1u32.to_le_bytes());
    bytes.extend_from_slice(&[0xb, 0, 0, 0]);
    bytes.extend_from_slice(&8u64.to_le_bytes());
    bytes.extend_from_slice(strings);
    let alias = t.path("alias.o");
    std::fs::write(&alias, bytes).unwrap();
    let user = t.cc("user.s", ".text\n.globl _main\n_main: b _alias\n");
    let library = t.path("provider.tbd");
    std::fs::write(&library, stub("/provider.dylib", "arm64", "_target", "")).unwrap();
    let image = linked(&t, "imported-alias", "arm64", &[&user, &alias, &library], &["-dylib", "-no_fixup_chains"]);
    assert!(objdump(&["--macho", "--bind"], &image).contains("_target"));
}

#[test]
fn dead_strip_follows_live_alias_chains_and_drops_unused_undefined_aliases() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let body = t.cc_for(
            &format!("{arch}-apple-macos11"),
            "body.s",
            ".data\n.globl _body\n_body: .quad _chain\n.comm _common,8,3\n.subsections_via_symbols\n",
        );
        // Keep the definitions in a different object: otherwise the assembler
        // resolves these into ordinary N_SECT labels, rather than N_INDR aliases.
        let object = t.cc_for(&format!("{arch}-apple-macos11"), "aliases.s",
            ".globl _main\n_main = _body\n.globl _unused\n_unused = _body\n.globl _chain\n_chain = _alias\n.globl _alias\n_alias = _common\n.globl _dead\n_dead = _missing\n");
        let image = linked(
            &t,
            arch,
            arch,
            &[&body, &object],
            &["-dylib", "-dead_strip", "-exported_symbol", "_main", "-no_fixup_chains"],
        );
        assert_eq!(pointer(&image, "_main", 0), sym_addr(&image, "_common"));
        let symbols = objdump(&["--syms"], &image);
        assert!(!symbols.lines().any(|line| line.ends_with(" _unused") || line.ends_with(" _dead")));
        let (_, failure) = link(
            &t,
            "required",
            arch,
            &[&body, &object],
            &["-dylib", "-dead_strip", "-exported_symbol", "_main", "-u", "_dead"],
        );
        assert!(!failure.status.success());
        assert!(String::from_utf8_lossy(&failure.stderr).contains("undefined symbol: _dead\n>>> referenced by -u"));
        let (_, duplicate) = link(
            &t,
            "duplicate",
            arch,
            &[&body, &object],
            &[
                "-dylib",
                "-dead_strip",
                "-exported_symbol",
                "_main",
                "-alias",
                "_body",
                "_unreferenced",
                "-alias",
                "_body",
                "_unreferenced",
            ],
        );
        assert!(!duplicate.status.success());
        assert!(String::from_utf8_lossy(&duplicate.stderr).contains("duplicate symbol: _unreferenced"));
    }
}

#[test]
fn stripped_data_atoms_keep_their_alignment_modulus_across_edits() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        for byte in [4, 9] {
            let object = t.cc_for(&format!("{arch}-apple-macos11"), "modulus.s",
                &format!(".data\n_a: .space 3\n.globl _b\n_b: .byte {byte}\n.p2align 4\n_c: .quad 0\n.subsections_via_symbols\n"));
            let image = linked(
                &t,
                arch,
                arch,
                &[&object],
                &["-dylib", "-dead_strip", "-exported_symbol", "_b", "--incremental"],
            );
            let address = sym_addr(&image, "_b");
            assert_eq!(address % 16, 3);
            let bytes = std::fs::read(&image).unwrap();
            assert_eq!(read_at_vmaddr(&bytes, address, 1).unwrap(), [byte]);
        }
    }
}

#[test]
fn default_string_folding_preserves_the_strongest_alignment() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let target = format!("{arch}-apple-macos11");
        let low = t.cc_for(&target, "low.s", ".cstring\n.asciz \"pad\"\nLdup: .asciz \"same\"\n.data\n.globl _pa\n_pa: .quad Ldup\n.subsections_via_symbols\n");
        let high = t.cc_for(&target, "high.s", ".cstring\n.p2align 4\nLdup: .asciz \"same\"\n.data\n.globl _pb\n_pb: .quad Ldup\n.subsections_via_symbols\n");
        let image = linked(&t, arch, arch, &[&low, &high], &["-dylib", "-no_fixup_chains"]);
        let address = pointer(&image, "_pa", 0);
        assert_eq!(pointer(&image, "_pb", 0), address);
        assert_eq!(address % 16, 0);
        assert_eq!(read_at_vmaddr(&std::fs::read(&image).unwrap(), address, 5).unwrap(), b"same\0");
    }
}

#[test]
fn icf_keeps_functions_with_unsupported_exception_tables_distinct() {
    let Some(t) = Md::with_tools() else { return };
    let tables = [("table", "Llsda"), ("tail", "Ltail"), ("outside", "Llsda+64"), ("zero", "_bss"), ("absent", "0")];
    for (arch, length) in [("arm64", 8), ("x86_64", 2)] {
        let mut code = String::from(".subsections_via_symbols\n.text\n");
        let mut unwind = String::from(".section __LD,__compact_unwind,regular,debug\n.p2align 3\n");
        for (group, target) in tables {
            for i in 0..2 {
                let name = format!("_{group}{i}");
                code += &format!(".globl {name}\n.private_extern {name}\n{name}: nop\nret\n");
                unwind += &format!(".quad {name}\n.long {length}, 0x02000000\n.quad _personality, {target}\n");
            }
        }
        code += ".data\n_personality: .long 1\n.section __DATA,__gcc_except_tab,regular\n\
                 Llsda: .quad _personality, _personality\nLtail: .quad 1\n.zerofill __DATA,__bss,_bss,24,3\n";
        code += &unwind;
        let obj = t.cc_for(&format!("{arch}-apple-macos11"), "frames.s", &code);
        let image = linked(&t, "frames.dylib", arch, &[&obj], &["-dylib", "--icf=all", "--no-incremental"]);
        for (group, folded) in [("table", true), ("tail", true), ("outside", false), ("zero", false), ("absent", true)]
        {
            let addr = |i| sym_addr(&image, &format!("_{group}{i}"));
            assert_eq!(addr(0) == addr(1), folded, "{arch}/{group}");
        }
        assert_ne!(sym_addr(&image, "_table0"), sym_addr(&image, "_tail0"));
    }
}

#[test]
fn classic_fixups_distinguish_imports_local_pointers_and_tls_thunks() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc(
        "mixed.s",
        ".data
.globl _ptr
_ptr: .quad _ptr+8, _foreign+16
.section __DATA,__thread_data,thread_local_regular
_value: .quad 42
.section __DATA,__thread_vars,thread_local_variables
.globl _descriptor
_descriptor: .quad __tlv_bootstrap,0,_value
",
    );
    let library = t.path("mixed.tbd");
    std::fs::write(&library, stub("/usr/lib/libmixed.dylib", "arm64", "_foreign, __tlv_bootstrap", "")).unwrap();
    let image = linked(&t, "mixed", "arm64", &[&object, &library], &["-dylib", "-no_fixup_chains"]);
    let binds = objdump(&["--macho", "--bind"], &image);
    let foreign = binds.lines().find(|line| line.contains("_foreign")).unwrap();
    assert!(foreign.split_whitespace().any(|word| word == "16"), "{binds}");
    assert!(binds.contains("__tlv_bootstrap"), "{binds}");
    let rebases = objdump(&["--macho", "--rebase"], &image);
    assert_eq!(rebases.matches("pointer").count(), 1, "{rebases}");
    assert_eq!(pointer(&image, "_ptr", 0), sym_addr(&image, "_ptr") + 8);
    assert_eq!(pointer(&image, "_descriptor", 16), 0);
}

#[test]
fn a_large_bss_only_requires_islands_for_distant_destinations() {
    let Some(t) = Md::with_tools() else { return };
    let caller = t.cc("near.s", ".text\n.globl _main\n_main: bl _near\nret\n.zerofill __DATA,__bss,_gap,0xa000000\n");
    let near = t.cc("target.s", ".text\n.globl _near\n_near: ret\n");
    let far = t.cc("far.s", ".section __FAR,__far,regular,pure_instructions\n.globl _far\n_far: b _main\n");
    let flags = ["-static", "-e", "_main", "--no-incremental"];
    for (i, objects) in [vec![caller.as_path(), near.as_path()], vec![caller.as_path(), near.as_path(), far.as_path()]]
        .iter()
        .enumerate()
    {
        let image = linked(&t, &format!("islands-{i}"), "arm64", objects, &flags);
        let bytes = std::fs::read(&image).unwrap();
        assert_eq!(section(&bytes, "__text").unwrap().size, 12);
        if i == 1 {
            let far = section(&bytes, "__far").unwrap();
            assert_eq!(far.size, 16);
            let code = read_at_vmaddr(&bytes, far.address, 16).unwrap();
            assert_eq!(Le::get_at::<u32>(&code, 0), 0x14000001);
            assert_eq!(Le::get_at::<u32>(&code, 12), 0xd61f0200);
        }
    }
}

/// Functions beyond branch range keep their unwind entries next to the
/// islands that reach their callees: `__unwind_info` is sized from placed
/// atoms, and again once islands are placed.
#[test]
fn islands_between_unwound_functions_keep_their_unwind_entries() {
    let Some(t) = Md::with_tools() else { return };
    let calls: String = (0..6).map(|i| format!(".globl _near{i}\n_near{i}: ret\n")).collect();
    let near = t.cc(
        "near-unwind.s",
        &format!(".text\n.globl _main\n_main: ret\n{calls}.zerofill __DATA,__bss,_gap,0xa000000\n"),
    );
    let far: String = (0..6)
        .map(|i| format!(".globl _far{i}\n.p2align 2\n_far{i}:\n.cfi_startproc\nbl _near{i}\nret\n.cfi_endproc\n"))
        .collect();
    let far = t.cc(
        "far-unwind.s",
        &format!(".section __FAR,__far,regular,pure_instructions\n{far}.subsections_via_symbols\n"),
    );
    let image = linked(&t, "islands-unwind", "arm64", &[&near, &far], &["-static", "-e", "_main", "--no-incremental"]);
    let bytes = std::fs::read(&image).unwrap();
    let far = section(&bytes, "__far").unwrap();
    assert!(far.size > 6 * 8, "islands: {far:?}");
    let info = objdump(&["--macho", "--unwind-info"], &image);
    // Every entry of the second-level pages, regular (`encoding=`) or
    // compressed (`encoding[i]=`): equal neighbours fold into one.
    let mut entries: Vec<(u64, u32)> = (info.lines())
        .filter(|line| line.contains("encoding") && !line.contains("LSDA"))
        .filter_map(|line| {
            let offset = line.split("function offset=0x").nth(1)?.get(..8)?;
            let encoding = line.rsplit("=0x").next()?.trim();
            Some((u64::from_str_radix(offset, 16).ok()?, u32::from_str_radix(encoding, 16).ok()?))
        })
        .collect();
    entries.sort_unstable();
    for i in 0..6 {
        let at = sym_addr(&image, &format!("_far{i}")) - 0x1_0000_0000;
        let covering = entries.iter().rev().find(|&&(offset, _)| offset <= at);
        assert!(covering.is_some_and(|&(_, encoding)| encoding != 0), "_far{i} at {at:#x}: {info}");
    }
}

#[test]
fn relocation_errors_follow_input_order_across_workers() {
    let Some(t) = Md::with_tools() else { return };
    let target = "arm64-apple-macos11";
    // The first job succeeds slowly. Workers can find errors in later
    // batches before the first worker reaches the second object.
    let slow = t.cc_for(target, "slow.s", ".text\n.globl _main\n_main:\n.rept 22000\nbl _ok\n.endr\nret\n");
    let errors: Vec<_> =
        (0..11).map(|i| t.cc_for(target, &format!("bad{i}.s"), ".text\nbl _unaligned\nret\n")).collect();
    let defs = t.cc_for(
        target,
        "defs.s",
        ".text\n.globl _ok\n_ok: ret\n.data\n.p2align 3\n.byte 1\n.globl _unaligned\n_unaligned: .quad 0\n",
    );
    let objects: Vec<_> = std::iter::once(&slow).chain(&errors).chain([&defs]).map(PathBuf::as_path).collect();
    for threads in ["1", "4"] {
        let (_, output) = link(
            &t,
            "errors",
            "arm64",
            &objects,
            &["-static", "-e", "_main", "--no-incremental", "-thread_count", threads],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success());
        assert!(stderr.contains("BRANCH26 out of range; references "), "{stderr}");
    }
}
