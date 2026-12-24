//! Inputs whose `-r` output must link as the inputs themselves do.
#![cfg(any(target_os = "linux", windows))]

use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::lld_pairs::{Image, LldPairs};
use bald_test_support_macho::macho::{exports_text, have_arm64_clang};
use std::path::Path;

/// The `-r` output of `inputs`, for a later link.
fn merged(t: &LldPairs, arch: &str, inputs: &[&Path], flags: &[&str]) -> std::path::PathBuf {
    t.link(arch, false, inputs, &[&["-r"][..], flags].concat(), true).0.unwrap()
}

/// `size` of `__text` in a dead-stripped link by bald and by ld64.lld.
fn text_sizes(t: &LldPairs, arch: &str, input: &[&Path]) -> [u64; 2] {
    let stub = t.stub("exports:\n  - targets: [ arm64-macos, x86_64-macos ]\n    symbols: [ dyld_stub_binder ]\n");
    let inputs = [input, &[&stub]].concat();
    t.both(arch, &inputs, &["-dead_strip"]).map(|image| image.section("__TEXT", "__text").unwrap().size)
}

/// Code before an alternate entry runs into it. Its copy, though it loses
/// to a strong definition, stays part of the function.
#[test]
fn a_losing_alternate_entry_stays_inside_its_function() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let first = t.asm(
        "arm64",
        ".globl _main,_a\n_main: b _a\n_a: mov w0,#1\n.globl _b\n.weak_definition _b\n.alt_entry _b\n\
         _b: add w0,w0,#5\nret\n.subsections_via_symbols\n",
    );
    let second = t.asm("arm64", ".globl _b\n.p2align 2\n_b: mov w0,#99\nret\n.subsections_via_symbols\n");
    let object = merged(&t, "arm64", &[&first, &second], &[]);
    // `_main` and all of `_a`; `_b`'s winner is dead.
    assert_eq!(text_sizes(&t, "arm64", &[&object]), [16, 16]);
}

/// The label `-r` gives a function's second frame description must not
/// begin an atom there, which dead stripping would remove.
#[test]
fn a_second_frame_description_does_not_split_its_function() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let input = t.asm(
        "x86_64",
        ".globl _main\n_main: jmp _f\n_f:\n.cfi_startproc\npushq %rbp\n.cfi_def_cfa_offset 16\n\
         .cfi_escape 0x2e, 0x10\nmovl $1, %eax\n.cfi_endproc\n.cfi_startproc\n.cfi_escape 0x2e, 0x10\n\
         addl $5, %eax\npopq %rbp\nretq\n.cfi_endproc\n.subsections_via_symbols\n",
    );
    let direct = text_sizes(&t, "x86_64", &[&input]);
    let object = merged(&t, "x86_64", &[&input], &[]);
    assert_eq!(text_sizes(&t, "x86_64", &[&object]), direct);
}

/// A label inside a data region splits the section, not the validity of
/// the entry that covers both sides.
#[test]
fn data_regions_may_contain_labels() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let input = t.asm(
        "arm64",
        ".globl _f\n_f: ret\n.data_region jt32\n.long 1\n_inside:\n.long 2\n.end_data_region\nret\n\
         .subsections_via_symbols\n",
    );
    let image = Image::read(&merged(&t, "arm64", &[&input], &[]));
    const LC_DATA_IN_CODE: u32 = 0x29;
    let command = image.commands(LC_DATA_IN_CODE)[0];
    let field = |at: usize| u32::from_le_bytes(command[at..at + 4].try_into().unwrap()) as usize;
    // One entry again: offset 4, length 8, kind 4 (DICE_KIND_JUMP_TABLE32).
    assert_eq!(&image.data[field(8)..][..field(12)], [4, 0, 0, 0, 8, 0, 4, 0]);
}

/// `-r` writes indirect pointer sections as plain data, which must still
/// combine with an input that has the indirect type.
#[test]
fn merged_indirect_pointers_combine_with_unmerged_ones() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    for kind in ["non_lazy_symbol_pointers", "lazy_symbol_pointers", "thread_local_variable_pointers"] {
        let [first, second] = ["_p", "_q"].map(|name| {
            t.asm(
                "arm64",
                &format!(
                    ".section __DATA,__ptrs,{kind}\n.p2align 3\n.globl {name}\n{name}: .indirect_symbol _ext\n\
                     .quad 0\n.subsections_via_symbols\n"
                ),
            )
        });
        let object = merged(&t, "arm64", &[&first], &[]);
        for inputs in [[&object, &second], [&second, &object]] {
            let inputs = inputs.map(|path| path.as_path());
            merged(&t, "arm64", &inputs, &[]);
            let (image, _) = t.link_ok("arm64", false, &inputs, &["-dylib", "-undefined", "dynamic_lookup"]);
            assert_eq!(image.section("__DATA", "__ptrs").unwrap().size, 16, "{kind}");
        }
    }
}

/// An alias whose target `-r` turns static keeps the target's address, and
/// the export lists apply to aliases as to other definitions.
#[test]
fn aliases_of_private_externs_survive_and_obey_export_lists() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let alias = t.asm("arm64", ".globl _main\n_main: ret\n.globl _b\n.set _b,_a\n.subsections_via_symbols\n");
    let target =
        t.asm("arm64", ".data\n.quad 1\n.globl _a\n.private_extern _a\n_a: .quad 7\n.subsections_via_symbols\n");
    for (flags, exported) in
        [(&[][..], true), (&["-exported_symbol", "_b"], true), (&["-unexported_symbol", "_b"], false)]
    {
        let object = merged(&t, "arm64", &[&alias, &target], flags);
        for reference in [false, true] {
            let (output, _) = t.link("arm64", reference, &[&object], &["-dylib"], true);
            let output = output.unwrap();
            assert_eq!(exports_text(&output).contains("_b"), exported, "{flags:?} {reference}");
            let image = Image::read(&output);
            assert_eq!(image.u64(image.value("_b")), 7, "{flags:?} {reference}");
        }
    }
}

/// The exception tables of twins differ in fields that relocations replace,
/// which ICF ignores only if it finds the relocations of each table.
#[test]
fn functions_with_equal_handlers_still_fold() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let function = |name: &str| {
        format!(
            "int {name}(int x) {{ try {{ return g(x); }} catch (int e) {{ return e; }}\n\
             catch (long e) {{ return h(x) + 1; }} catch (char *e) {{ return h(2); }} }}\n"
        )
    };
    let source = ["int g(int), h(int);\n".to_string(), function("first"), function("second"), function("third")];
    let input = t.cc("arm64", &source.concat(), &["-O2"], "cpp");
    let stub = t.stub(
        "exports:\n  - targets: [ arm64-macos ]\n    symbols: [ dyld_stub_binder, __Z1gi, __Z1hi, ___gxx_personality_v0,\n      \
         ___cxa_begin_catch, ___cxa_end_catch, __Unwind_Resume, __ZTIi, __ZTIl, __ZTIPc, __ZSt9terminatev ]\n",
    );
    let object = merged(&t, "arm64", &[&input], &[]);
    for input in [&input, &object] {
        let (image, _) = t.link_ok("arm64", false, &[input, &stub], &["-dylib", "--icf=all"]);
        let [first, second, third] = ["__Z5firsti", "__Z6secondi", "__Z5thirdi"].map(|name| image.value(name));
        assert_eq!((second, third), (first, first), "{}", input.display());
    }
}

/// A debugger finds the source of a static function by the object that its
/// map names. A merged object holds two functions of one name.
#[test]
fn a_second_merge_keeps_the_debug_map_of_the_first() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let [first, second] = ["one", "two"].map(|name| {
        let source =
            format!("static __attribute__((noinline)) int same(int x) {{ return x * 3; }}\nint {name}(int x) {{ return same(x); }}\n");
        t.cc("arm64", &source, &["-g", "-O1"], "c")
    });
    let once = merged(&t, "arm64", &[&first, &second], &[]);
    let twice = merged(&t, "arm64", &[&once], &[]);
    const N_OSO: u8 = 0x66;
    for path in [&once, &twice] {
        let owners: Vec<String> =
            Image::read(path).stabs().into_iter().filter(|s| s.n_type == N_OSO).map(|s| s.name).collect();
        assert_eq!(owners, [&first, &second].map(|input| input.to_str().unwrap()), "{}", path.display());
    }
    let map =
        |path: &Path| Image::read(path).stabs().into_iter().map(|s| (s.name, s.n_type, s.n_value)).collect::<Vec<_>>();
    assert_eq!(map(&twice), map(&once));
}
