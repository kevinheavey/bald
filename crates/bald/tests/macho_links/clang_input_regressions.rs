#![cfg(any(target_os = "linux", windows))]
use bald_test_support_drivers::{CheckedCommand, uncached, write_fixture};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use bald_test_support_base::bald_executable;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_macho::macho::{Md, assert_success, objdump};
use bald_test_support_macho::tbd::{Tbd, stub_sdk};

/// A stand-in SDK whose libSystem stub exports `_puts`, plus `libw`, a
/// dylib exporting the weak definition `_wdef` and the strong `_strong`.
fn sdk(t: &Md) -> PathBuf {
    stub_sdk(
        t.path("sdk"),
        &[
            (
                "libSystem.tbd",
                Tbd::new("/usr/lib/libSystem.B.dylib", "_puts, dyld_stub_binder, __tlv_bootstrap").version("1"),
            ),
            ("libw.tbd", Tbd::new("/usr/lib/libw.dylib", "_strong").version("1").weak("_wdef")),
        ],
    )
}

fn link(program: &Path, arch: &str, root: &Path, out: &Path, args: &[&str]) -> Output {
    uncached(program)
        .args(["-arch", arch, "-platform_version", "macos", "11.0", "13.0", "-syslibroot"])
        .arg(root)
        .arg("-lSystem")
        .arg("-o")
        .arg(out)
        .args(args)
        .output()
        .unwrap()
}

/// The `dyld information` rows (`--dyld-info`) of a chained-fixups image
/// that bind `name`, as `(dylib column, symbol)`.
fn chained_binds(image: &Path, name: &str) -> Vec<String> {
    objdump(&["--macho", "--dyld-info"], image)
        .lines()
        .filter(|line| line.contains(" bind ") && line.split_whitespace().last() == Some(name))
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// ld64.lld 23 gives every chained-fixups import that needs weak coalescing the
/// weak-lookup ordinal (`BIND_SPECIAL_DYLIB_WEAK_LOOKUP`, -3), whatever the
/// namespace: `ordinalForSymbol` checks `needsWeakBind` before
/// `ordinalForDylibSymbol` picks the flat ordinal.
#[test]
fn flat_namespace_chained_weak_definition_import_uses_weak_lookup() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let mut failures = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let object = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            &format!("main_{arch}.c"),
            "int wdef(void), strong(void);\nvoid *p = (void *)wdef;\n\
             int main(void) { return wdef() + strong(); }\n",
            &["-O1"],
        );
        let object = object.display().to_string();
        let args = ["-flat_namespace", "-fixup_chains", "-lw", object.as_str()];
        let reference = t.path(&format!("ref_{arch}"));
        assert_success(&link(&reference_lld_path(Flavor::Ld64Lld), arch, &root, &reference, &args), "ld64.lld");
        let expected = chained_binds(&reference, "_wdef");
        assert!(
            !expected.is_empty() && expected.iter().all(|row| row.contains(" weak _wdef")),
            "{arch}: reference binds {expected:?}"
        );
        let ours = t.path(&format!("bald_{arch}"));
        assert_success(&link(&bald_executable(), arch, &root, &ours, &args), "bald");
        let got = chained_binds(&ours, "_wdef");
        if got.len() != expected.len() || !got.iter().all(|row| row.contains(" weak _wdef")) {
            failures.push(format!("{arch}: {got:?}"));
        }
    }
    assert!(
        failures.is_empty(),
        "ld64.lld 23 imports a weak definition with the weak-lookup ordinal under -flat_namespace \
         -fixup_chains; bald used flat lookup: {failures:?}"
    );
}

/// ld64.lld 23 treats an absolute symbol like any other definition under
/// `-dead_strip`: in an executable (no `-export_dynamic`) only the entry point,
/// `-u` names and no-dead-strip symbols are roots, and an absolute `Defined`
/// without a section is live only once something refers to it
/// (`Defined::isLive` reads `used`, set by `markLive`). So an unreferenced
/// global `_abs_sym = 0x1234` is neither in the symbol table nor in the export
/// trie of `-dead_strip` output.
#[test]
fn dead_strip_removes_unreferenced_absolute_symbol() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let mut failures = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let source = t.path(&format!("abs_{arch}.s"));
        let ret = if arch == "arm64" { "ret" } else { "retq" };
        std::fs::write(
            &source,
            format!(
                "  .section __TEXT,__text,regular,pure_instructions\n  .globl _main\n_main: {ret}\n\
                 \x20 .globl _unused\n_unused: {ret}\n  .globl _abs_sym\n  _abs_sym = 0x1234\n\
                 .subsections_via_symbols\n"
            ),
        )
        .unwrap();
        let object = source.with_extension("o");
        Command::new("llvm-mc")
            .args([&format!("-triple={arch}-apple-macos11"), "-filetype=obj", "-o"])
            .arg(&object)
            .arg(&source)
            .checked_output();
        let object = object.display().to_string();
        let args = ["-dead_strip", object.as_str()];
        let names = |image: &Path| {
            let symbols = objdump(&["--macho", "--syms"], image);
            let exports = objdump(&["--macho", "--exports-trie"], image);
            (symbols.contains("_unused"), symbols.contains("_abs_sym"), exports.contains("_abs_sym"))
        };
        let reference = t.path(&format!("ref_abs_{arch}"));
        assert_success(&link(&reference_lld_path(Flavor::Ld64Lld), arch, &root, &reference, &args), "ld64.lld");
        assert_eq!(names(&reference), (false, false, false), "{arch}: reference");
        let ours = t.path(&format!("bald_abs_{arch}"));
        assert_success(&link(&bald_executable(), arch, &root, &ours, &args), "bald");
        let got = names(&ours);
        if got != (false, false, false) {
            failures.push(format!("{arch}: (_unused in symtab, _abs_sym in symtab, _abs_sym exported) = {got:?}"));
        }
    }
    assert!(failures.is_empty(), "ld64.lld 23 dead-strips an unreferenced absolute symbol; bald kept it: {failures:?}");
}

#[test]
fn straddling_thread_vars_relocation_is_not_an_internal_error() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let object = t.compile(
        &["clang", "-target", "x86_64-apple-macos11"],
        "tlv.c",
        "__thread int a = 1;\n__thread int b = 2;\nint main(void) { return a + b; }\n",
        &["-O1"],
    );
    let mut bytes = std::fs::read(&object).unwrap();
    // Find __thread_vars and its relocation at r_address 0x18.
    let ncmds = u32::from_le_bytes(bytes[16..20].try_into().unwrap()) as usize;
    let mut offset = 32;
    let mut patched = false;
    for _ in 0..ncmds {
        let cmd = u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap());
        let size = u32::from_le_bytes(bytes[offset + 4..offset + 8].try_into().unwrap()) as usize;
        if cmd == 0x19 {
            let nsects = u32::from_le_bytes(bytes[offset + 64..offset + 68].try_into().unwrap()) as usize;
            for index in 0..nsects {
                let header = offset + 72 + 80 * index;
                if &bytes[header..header + 13] != b"__thread_vars" {
                    continue;
                }
                let reloff = u32::from_le_bytes(bytes[header + 56..header + 60].try_into().unwrap()) as usize;
                let nreloc = u32::from_le_bytes(bytes[header + 60..header + 64].try_into().unwrap()) as usize;
                for r in 0..nreloc {
                    let at = reloff + 8 * r;
                    if u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) == 0x18 {
                        bytes[at..at + 4].copy_from_slice(&0x15u32.to_le_bytes());
                        patched = true;
                        break;
                    }
                }
            }
        }
        offset += size;
    }
    assert!(patched, "the descriptor relocation at 0x18 was not found");
    let mutated = write_fixture(t.path("tlv_mutated.o"), &bytes);
    let mutated = mutated.display().to_string();
    let reference = t.path("ref_tlv");
    let args = ["-dead_strip", mutated.as_str()];
    assert_success(&link(&reference_lld_path(Flavor::Ld64Lld), "x86_64", &root, &reference, &args), "ld64.lld");
    let ours = t.path("bald_tlv");
    let out = link(&bald_executable(), "x86_64", &root, &ours, &args);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("internal-invariant"),
        "a straddling __thread_vars relocation is an input error at worst, not an internal invariant failure: {stderr}"
    );
}

/// Assemble `source` for `arch` with llvm-mc.
fn assemble(t: &Md, arch: &str, name: &str, source: &str) -> PathBuf {
    let path = write_fixture(t.path(name), source);
    let object = path.with_extension("o");
    Command::new("llvm-mc")
        .args([&format!("-triple={arch}-apple-macos11"), "-filetype=obj", "-o"])
        .arg(&object)
        .arg(&path)
        .checked_output();
    object
}

/// The addresses `llvm-objdump --rebase` lists for a classic-fixups image.
fn classic_rebases(image: &Path) -> Vec<u64> {
    objdump(&["--macho", "--rebase"], image)
        .lines()
        .filter(|line| line.ends_with("pointer"))
        .filter_map(|line| line.split_whitespace().nth(2))
        .map(|address| u64::from_str_radix(address.trim_start_matches("0x"), 16).unwrap())
        .collect()
}

/// When two objects define the same weak data symbol, ld64.lld 23 keeps the
/// first definition and drops the other copy with all of its relocations. With
/// `-fixup_chains` the duplicated `_d1` fixup makes the link fail ("chained
/// fixups at 0x4000 and 0x4000 overlap or are not a multiple of 4 bytes apart").
/// arm64 and x86_64 alike.
#[test]
fn dropped_weak_copy_contributes_no_fixups() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let mut failures = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let ret = if arch == "arm64" { "ret" } else { "retq" };
        let first = assemble(
            &t,
            arch,
            &format!("first_{arch}.s"),
            &format!(
                "  .section __TEXT,__text,regular,pure_instructions\n  .globl _main\n_main: {ret}\n\
                 \x20 .section __DATA,__data\n  .p2align 3\n  .globl _d1\n  .weak_definition _d1\n\
                 _d1: .quad _main\n  .globl _d5\n_d5: .quad 0\n.subsections_via_symbols\n"
            ),
        );
        let second = assemble(
            &t,
            arch,
            &format!("second_{arch}.s"),
            "  .section __DATA,__data\n  .p2align 3\n  .globl _d1\n  .weak_definition _d1\n\
             _d1:\n_w: .quad _d5+8\n  .quad _d5\n.subsections_via_symbols\n",
        );
        let (first, second) = (first.display().to_string(), second.display().to_string());
        let reference = t.path(&format!("ref_weak_{arch}"));
        let args = [first.as_str(), second.as_str()];
        assert_success(&link(&reference_lld_path(Flavor::Ld64Lld), arch, &root, &reference, &args), "ld64.lld");
        let expected = classic_rebases(&reference);
        assert_eq!(expected.len(), 1, "{arch}: reference rebases only _d1's pointer");
        let ours = t.path(&format!("bald_weak_{arch}"));
        assert_success(&link(&bald_executable(), arch, &root, &ours, &args), "bald");
        let got = classic_rebases(&ours);
        if got.len() != 1 {
            failures.push(format!("{arch}: classic rebases at {got:x?}"));
        }
        let chained = t.path(&format!("bald_weak_chained_{arch}"));
        let args = ["-fixup_chains", first.as_str(), second.as_str()];
        let out = link(&bald_executable(), arch, &root, &chained, &args);
        if !out.status.success() {
            failures.push(format!("{arch} -fixup_chains: {}", String::from_utf8_lossy(&out.stderr).trim()));
        }
    }
    assert!(
        failures.is_empty(),
        "ld64.lld 23 drops the losing weak copy's relocations; bald turned them into fixups at the \
         winner's address: {failures:?}"
    );
}

/// An assembler fills a `non_lazy_symbol_pointers` or `lazy_symbol_pointers`
/// slot through the LC_DYSYMTAB indirect table, with no relocation. A 64-bit
/// object's slots were left as zeros with no bind or rebase, so the load
/// through them read null.
#[test]
fn indirect_symbol_pointer_slots_bind_and_rebase_in_64_bit_objects() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let mut failures = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let source = t.path(&format!("indirect_{arch}.s"));
        let ret = if arch == "arm64" { "ret" } else { "retq" };
        std::fs::write(
            &source,
            format!(
                "  .text\n  .globl _main\n_main: {ret}\n  .globl _local_def\n_local_def: {ret}\n\
                 \x20 .non_lazy_symbol_pointer\nL_nl:\n  .indirect_symbol _strong\n  .quad 0\n\
                 L_nl2:\n  .indirect_symbol _local_def\n  .quad 0\n\
                 \x20 .lazy_symbol_pointer\nL_lz:\n  .indirect_symbol _strong\n  .quad 0\n"
            ),
        )
        .unwrap();
        let object = source.with_extension("o");
        Command::new("llvm-mc")
            .args([&format!("-triple={arch}-apple-macos11"), "-filetype=obj", "-o"])
            .arg(&object)
            .arg(&source)
            .checked_output();
        let object = object.display().to_string();
        let out = t.path(&format!("indirect_{arch}"));
        assert_success(&link(&bald_executable(), arch, &root, &out, &["-fixup_chains", "-lw", &object]), "bald");
        let binds = chained_binds(&out, "_strong");
        let local = objdump(&["--macho", "--syms"], &out)
            .lines()
            .find(|line| line.ends_with(" _local_def"))
            .and_then(|line| u64::from_str_radix(line.split_whitespace().next()?, 16).ok())
            .unwrap();
        let rebased = objdump(&["--macho", "--dyld-info"], &out).lines().any(|line| {
            line.contains(" rebase ")
                && line.split_whitespace().last().and_then(|v| u64::from_str_radix(v.trim_start_matches("0x"), 16).ok())
                    == Some(local)
        });
        if binds.len() != 2 || !rebased {
            failures.push(format!("{arch}: binds {binds:?}, rebase to _local_def {rebased}"));
        }
    }
    assert!(failures.is_empty(), "indirect pointer slots were not bound or rebased: {failures:?}");
}

/// A section in `__LINKEDIT` or `__PAGEZERO`, from an input or a
/// `section$start$` reference, became a second segment of that name, which
/// dyld refuses. It is now a link error.
#[test]
fn sections_in_linkedit_or_pagezero_are_refused() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    for (name, data) in [
        ("linkedit_input", ".section __LINKEDIT,__foo\n.quad 7\n"),
        ("linkedit_start", ".data\n.quad section$start$__LINKEDIT$__foo\n"),
        ("pagezero_start", ".data\n.quad section$start$__PAGEZERO$__foo\n"),
    ] {
        let source = t.path(&format!("{name}.s"));
        std::fs::write(&source, format!(".text\n.globl _main\n_main: ret\n{data}")).unwrap();
        let object = source.with_extension("o");
        Command::new("llvm-mc")
            .args(["-triple=arm64-apple-macos11", "-filetype=obj", "-o"])
            .arg(&object)
            .arg(&source)
            .checked_output();
        let output = link(&bald_executable(), "arm64", &root, &t.path(name), &[&object.display().to_string()]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("cannot be placed in the"), "{name}: {stderr}");
    }
}

fn partial_link(inputs: &[&Path], out: &Path) {
    let output =
        uncached(bald_executable()).args(["-arch", "arm64", "-r", "-o"]).arg(out).args(inputs).output().unwrap();
    assert_success(&output, "bald -r");
}

/// A lazy pointer's own relocation (`.quad helper`, the classic
/// `dyld_stub_binding_helper`) only gives the slot's initial value: dyld binds
/// the slot to its indirect symbol. The relocation used to win, so calls
/// through the slot reached the helper, and the import was never bound.
#[test]
fn lazy_pointer_slots_bind_their_indirect_symbol_over_an_initial_value() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let object = assemble(
        &t,
        "x86_64",
        "lazy.s",
        "  .text\n  .globl _main\n_main:\n  callq *Llazy(%rip)\n  retq\nLhelper:\n  retq\n\
         \x20 .lazy_symbol_pointer\nLlazy:\n  .indirect_symbol _strong\n  .quad Lhelper\n\
         \x20 .lazy_symbol_pointer\nLlazy2:\n  .indirect_symbol _strong\n  .quad 6\n",
    );
    let out = t.path("lazy");
    assert_success(
        &link(&bald_executable(), "x86_64", &root, &out, &["-fixup_chains", "-lw", &object.display().to_string()]),
        "bald",
    );
    let binds = chained_binds(&out, "_strong");
    assert!(binds.len() == 2 && binds.iter().all(|row| row.contains(" bind 0x0 libw _strong")), "{binds:?}");
}

/// `-r` output has no indirect symbol table, so stub and pointer sections
/// must not keep types that make a reader index one: relinking such output
/// failed on a slot with no relocation (an absolute indirect entry).
#[test]
fn partial_links_leave_no_pointer_sections_without_an_indirect_table() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let object = assemble(
        &t,
        "arm64",
        "pointers.s",
        ".text\n.globl _main\n_main: ret\n.non_lazy_symbol_pointer\nL1:\n.indirect_symbol _strong\n.quad 0\n\
         L2:\n.indirect_symbol _absx\n.quad 0x5555\n_absx = 0x5555\n",
    );
    let partial = t.path("partial.o");
    partial_link(&[&object], &partial);
    let out = t.path("pointers");
    assert_success(
        &link(&bald_executable(), "arm64", &root, &out, &["-fixup_chains", "-lw", &partial.display().to_string()]),
        "bald",
    );
    assert_eq!(chained_binds(&out, "_strong").len(), 1);
    let contents = objdump(&["--macho", "-s", "-j", "__nl_symbol_ptr"], &out);
    assert!(contents.contains(" 00005555 00000000"), "{contents}");
}

/// ld64 -r writes a debug map (stabs) in place of the objects' DWARF. A
/// partial link of such an object dropped its map, losing its debug info.
#[test]
fn partial_links_carry_an_input_debug_map_over() {
    let Some(t) = Md::with_tools() else { return };
    let helper = t.compile(
        &["clang", "-target", "arm64-apple-macos11"],
        "helper.c",
        "int helper(int x) { return x * 3 + 1; }\n",
        &["-g", "-O1"],
    );
    let main = t.compile(
        &["clang", "-target", "arm64-apple-macos11"],
        "main.c",
        "int helper(int);\nint main(void) { return helper(2); }\n",
        &["-g", "-O1"],
    );
    let mapped = t.path("mapped.o");
    partial_link(&[&helper], &mapped);
    let stabs_only = t.path("stabs_only.o");
    let mut objcopy = Command::new("llvm-objcopy");
    for line in objdump(&["-h"], &mapped).lines().filter(|line| line.ends_with(" DEBUG")) {
        objcopy.arg(format!("--remove-section=__DWARF,{}", line.split_whitespace().nth(1).unwrap()));
    }
    objcopy.arg(&mapped).arg(&stabs_only).checked_output();
    let combined = t.path("combined.o");
    partial_link(&[&main, &stabs_only], &combined);
    let symbols = bald_test_support_macho::macho::nm_with(&["-ap"], &combined);
    let address = |kind: &str| {
        symbols
            .lines()
            .find(|line| line.contains(kind) && line.ends_with(" _helper"))
            .map(|line| line.split_whitespace().next().unwrap().to_owned())
    };
    assert!(address(" FUN ").is_some() && address(" FUN ") == address(" T "), "{symbols}");
}

/// A `.symbol_resolver` definition returns the function's address; its
/// callers and export must go through a resolver stub, which bald does not
/// write. It was exported and called as the function itself.
#[test]
fn symbol_resolvers_are_refused() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let object = assemble(
        &t,
        "arm64",
        "resolver.s",
        ".text\n.globl _main\n_main: b _foo\n.globl _foo\n.symbol_resolver _foo\n_foo:\n  adr x0, _main\n  ret\n",
    );
    let output = link(&bald_executable(), "arm64", &root, &t.path("resolver"), &[&object.display().to_string()]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("symbol resolvers"), "{stderr}");
}

/// An exported absolute symbol is a dead-strip root like any exported
/// definition. With an export list in effect `-dead_strip` dropped it: a
/// dylib lost the export, and naming it in `-exported_symbols_list` failed.
#[test]
fn dead_strip_keeps_exported_absolute_symbols_under_export_lists() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let object = assemble(
        &t,
        "arm64",
        "absolute.s",
        ".text\n.globl _main\n_main: ret\n.globl _abs_sym\n_abs_sym = 0x1234\n.subsections_via_symbols\n",
    );
    let object = object.display().to_string();
    let empty = write_fixture(t.path("empty.txt"), "");
    let list = write_fixture(t.path("exports.txt"), "_abs_sym\n_main\n");
    for (name, flags) in [
        ("lib.dylib", vec!["-dylib", "-unexported_symbols_list", empty.to_str().unwrap()]),
        ("exe", vec!["-exported_symbols_list", list.to_str().unwrap()]),
    ] {
        let out = t.path(name);
        let mut args = vec!["-dead_strip", object.as_str()];
        args.extend(flags);
        assert_success(&link(&bald_executable(), "arm64", &root, &out, &args), name);
        let exports = objdump(&["--macho", "--exports-trie"], &out);
        assert!(exports.lines().any(|line| line.ends_with(" _abs_sym [absolute]")), "{name}: {exports}");
    }
}

/// ld64 prefers a private-extern weak copy over an auto-hidden
/// (`.weak_def_can_be_hidden`) one, so the definition stays hidden and an
/// export list cannot export it. The merge forgot the private-extern copy and
/// the export list exported it.
#[test]
fn private_extern_weak_copy_stays_hidden_beside_an_auto_hidden_one() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let main =
        assemble(&t, "arm64", "main.s", ".text\n.globl _main\n_main: ret\n.data\n.globl _tab\n_tab: .quad _s1\n");
    let private = assemble(
        &t,
        "arm64",
        "private.s",
        ".data\n.globl _s1\n.private_extern _s1\n.weak_definition _s1\n_s1: .quad 1\n",
    );
    let auto = assemble(&t, "arm64", "auto.s", ".data\n.globl _s1\n.weak_def_can_be_hidden _s1\n_s1: .quad 2\n");
    let list = write_fixture(t.path("exports.txt"), "_s*\n_main\n");
    for (index, order) in [[&private, &auto], [&auto, &private]].into_iter().enumerate() {
        let out = t.path(&format!("out{index}"));
        let mut args = vec![main.to_str().unwrap(), "-exported_symbols_list", list.to_str().unwrap()];
        args.extend(order.iter().map(|path| path.to_str().unwrap()));
        assert_success(&link(&bald_executable(), "arm64", &root, &out, &args), "bald");
        let exports = objdump(&["--macho", "--exports-trie"], &out);
        assert!(!exports.contains("_s1"), "{exports}");
    }
}

/// ld64 dead-strips nothing symbol-delimited from an object without
/// `MH_SUBSECTIONS_VIA_SYMBOLS`: an `__interpose` table or a data section
/// read by name has no reference to keep it. `-dead_strip` dropped both, so
/// the interposition silently stopped happening. With subsections both go:
/// both of Xcode 16.4's linkers do so on arm64 and x86-64 Macs.
#[test]
fn dead_strip_keeps_whole_objects_without_subsections() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let source = ".text\n.globl _main\n_main: ret\n.globl _my_puts\n_my_puts: ret\n\
        .section __DATA,__interpose,interposing\n.quad _my_puts\n.quad _puts\n\
        .data\n.globl _table\n_table: .quad 5\n.cstring\nL_unused: .asciz \"gone\"\n";
    for (name, subsections) in [("whole", false), ("split", true)] {
        let text = if subsections { format!("{source}.subsections_via_symbols\n") } else { source.to_string() };
        let object = assemble(&t, "arm64", &format!("{name}.s"), &text);
        let out = t.path(name);
        assert_success(
            &link(&bald_executable(), "arm64", &root, &out, &["-dead_strip", object.to_str().unwrap()]),
            name,
        );
        let headers = objdump(&["--macho", "--section-headers"], &out);
        for section in ["__interpose", "__data"] {
            assert_eq!(headers.contains(section), !subsections, "{name}: {headers}");
        }
        assert!(!headers.contains("__cstring"), "{name}: {headers}");
    }
}

/// An `-alias` of a hidden absolute symbol is a global absolute export, as
/// ld64's `scopeGlobal` alias atom is. The symbol table called it external
/// while the export trie left it out, so clients could not bind it.
#[test]
fn aliases_of_hidden_absolute_symbols_are_exported() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let object = assemble(
        &t,
        "arm64",
        "absolute.s",
        ".text\n.globl _f\n_f: ret\n.private_extern _habs\n.globl _habs\n_habs = 0x1234\n.subsections_via_symbols\n",
    );
    for (name, extra) in [("plain", vec![]), ("listed", vec!["-dead_strip", "-exported_symbol", "_pabs"])] {
        let out = t.path(&format!("{name}.dylib"));
        let mut args = vec!["-dylib", object.to_str().unwrap(), "-alias", "_habs", "_pabs"];
        args.extend(extra);
        assert_success(&link(&bald_executable(), "arm64", &root, &out, &args), name);
        let exports = objdump(&["--macho", "--exports-trie"], &out);
        assert!(exports.lines().any(|line| line.ends_with(" _pabs [absolute]")), "{name}: {exports}");
        assert!(!exports.contains("_habs"), "{name}: {exports}");
    }
}

/// Without dyld nothing applies chained fixups or reads `__init_offsets`, so
/// ld64 gives a static executable neither: its startup code walks
/// `__mod_init_func`. bald converted the initializers to offsets, so they
/// never ran.
#[test]
fn static_executables_keep_initializer_pointers() {
    let Some(t) = Md::with_tools() else { return };
    let source =
        ".text\n.globl start\nstart: ret\n_init: ret\n.section __DATA,__mod_init_func,mod_init_funcs\n.quad _init\n";
    for arch in ["x86_64", "arm64"] {
        let object = assemble(&t, arch, &format!("static-{arch}.s"), source);
        let out = t.path(&format!("static-{arch}"));
        for explicit in [false, true] {
            let output = uncached(bald_executable())
                .args(["-arch", arch, "-platform_version", "macos", "13.0", "13.0", "-static"])
                .args(explicit.then_some("-init_offsets"))
                .args(["-e", "start", "-o"])
                .arg(&out)
                .arg(&object)
                .output()
                .unwrap();
            assert_success(&output, arch);
            let headers = objdump(&["--macho", "--section-headers"], &out);
            assert!(
                headers.contains("__mod_init_func") && !headers.contains("__init_offsets"),
                "{arch} explicit={explicit}: {headers}"
            );
        }
    }
}

/// ld64 refuses an x86_64h (Haswell) object in a plain x86_64 image, which
/// would run its Haswell-only code on any x86_64 CPU; the reverse is fine.
#[test]
fn haswell_objects_are_refused_in_plain_x86_64_images() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let haswell = assemble(&t, "x86_64h", "haswell.s", ".text\n.globl _f\n_f: vpbroadcastd %xmm0, %ymm1\nret\n");
    let plain = assemble(&t, "x86_64", "plain.s", ".text\n.globl _main\n_main: ret\n");
    let (haswell, plain) = (haswell.to_str().unwrap(), plain.to_str().unwrap());
    let output = link(&bald_executable(), "x86_64", &root, &t.path("plain-out"), &[plain, haswell]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("different x86_64 sub-type"), "{stderr}");
    let output = link(&bald_executable(), "x86_64h", &root, &t.path("haswell-out"), &[plain, haswell]);
    assert_success(&output, "x86_64h");
}

/// Nor does arm64 code mix with arm64e's, which signs the pointers it calls
/// through, or armv7s and armv7k code go into a plain armv7 image.
#[test]
fn objects_of_another_arm_sub_type_are_refused() {
    let Some(t) = Md::with_tools() else { return };
    let object = |arch: &str| {
        let name = arch.replace('.', "_");
        assemble(&t, arch, &format!("{name}.s"), &format!(".globl _{name}\n_{name}: nop\n"))
    };
    for (output, input, accepted) in [
        (Some("arm64e"), "arm64", false),
        (Some("arm64"), "arm64e", false),
        (None, "arm64", false),
        (Some("armv7"), "armv7s", false),
        (Some("armv7"), "armv7k", false),
        (Some("armv7s"), "armv7", true),
    ] {
        let own = object(output.unwrap_or("arm64e"));
        let mut command = uncached(bald_executable());
        if let Some(arch) = output {
            command.args(["-arch", arch]);
        }
        command.args(["-platform_version", "macos", "11.0", "11.0", "-dylib", "-o"]).arg(t.path("mixed"));
        let result = command.args([own, object(input)]).output().unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.success(), accepted, "{input} into {output:?}: {stderr}");
        assert!(accepted || stderr.contains("sub-type"), "{input} into {output:?}: {stderr}");
    }
}

/// A losing weak copy's atom may hold more than the copy: the rest of a
/// section without subsections, or code after an `l` label. Folding that
/// atom onto the winning copy sent a reference to the extra code to the
/// winner plus its offset, into unrelated code.
#[test]
fn losing_weak_atoms_keep_the_code_beyond_the_copy() {
    let Some(t) = Md::with_tools() else { return };
    let root = sdk(&t);
    let weak = ".text\n.globl _w\n.weak_definition _w\n.p2align 2\n_w: mov w0, #";
    let winner = assemble(
        &t,
        "arm64",
        "winner.s",
        &format!("{weak}1\n ret\n.globl _main\n_main: ret\n.subsections_via_symbols\n"),
    );
    for (name, helper, subsections) in
        [("plain", "l_helper", ""), ("named", "_helper", ""), ("split", "l_helper", ".subsections_via_symbols\n")]
    {
        let loser = assemble(
            &t,
            "arm64",
            &format!("{name}.s"),
            &format!(
                "{weak}2\n ret\n{helper}: mov w0, #42\n ret\n.data\n.globl _ptr\n.p2align 3\n_ptr: .quad {helper}\n{subsections}"
            ),
        );
        let out = t.path(name);
        let inputs = [winner.to_str().unwrap(), loser.to_str().unwrap(), "-fixup_chains"];
        assert_success(&link(&bald_executable(), "arm64", &root, &out, &inputs), name);
        let fixups = objdump(&["--macho", "--dyld-info"], &out);
        let target = fixups
            .lines()
            .find(|line| line.contains(" __data ") && line.contains(" rebase "))
            .and_then(|line| line.split_whitespace().last())
            .and_then(|target| target.strip_prefix("0x"))
            .unwrap_or_else(|| panic!("{name}: {fixups}"))
            .to_ascii_lowercase();
        let code = objdump(&["-d", "--no-show-raw-insn"], &out);
        let instruction = code.lines().find(|line| line.trim_start().starts_with(&format!("{target}:")));
        assert!(instruction.is_some_and(|line| line.contains("#0x2a")), "{name}: {target}\n{code}");
    }
}
