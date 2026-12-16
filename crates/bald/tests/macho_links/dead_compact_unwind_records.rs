use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::{macho_sections, symbol_table};
use bald_test_support_macho::macho::{Md, objdump, sym_addr};

/// Rewrite every section-based `__compact_unwind` function field as an
/// extern relocation against the symbol at that address, as `ld -r` output
/// names global functions. Assemblers only write the section-based form.
fn extern_function_fields(object: &std::path::Path) {
    let mut bytes = std::fs::read(object).unwrap();
    let symbols = symbol_table(&bytes);
    let unwind = macho_sections(&bytes).1.into_iter().find(|s| s.name == "__compact_unwind").unwrap();
    for k in 0..unwind.nreloc as usize {
        let entry = unwind.reloff as usize + 8 * k;
        let address = Le::get_at::<u32>(&bytes, entry) as usize;
        let info = Le::get_at::<u32>(&bytes, entry + 4);
        // Only the function field (offset 0 of each 32-byte record).
        if info & (1 << 27) != 0 || !address.is_multiple_of(32) {
            continue;
        }
        let field = unwind.file_offset as usize + address;
        let target = Le::get_at::<u64>(&bytes, field);
        let index = symbols
            .iter()
            .position(|s| s.n_type & 0x0e == 0x0e && s.n_value == target && s.name.starts_with('_'))
            .unwrap();
        bytes[field..field + 8].copy_from_slice(&0u64.to_le_bytes());
        bytes[entry + 4..entry + 8].copy_from_slice(&(index as u32 | 3 << 25 | 1 << 27).to_le_bytes());
    }
    std::fs::write(object, bytes).unwrap();
}

/// A dead-stripped function's compact-unwind record has no address. In a
/// dylib, based at 0, it must not be emitted at offset 0: that described the
/// header's bytes with the dead function's frame, ended `_live`'s unwind
/// info `length` bytes into the image, and overran the reserved section.
#[test]
fn dead_records_named_by_symbol_leave_no_unwind_entry_in_a_dylib() {
    let Some(t) = Md::with_tools() else { return };
    for (arch, live, dead) in [("arm64", 0x0400_0000u32, 0x0200_0000u32), ("x86_64", 0x0100_0000, 0x0200_0000)] {
        let ret = if arch == "arm64" { "ret\n.space 0x3fc" } else { "ret\n.space 0x3ff" };
        let source = format!(
            ".text\n.globl _live\n.p2align 2\n_live:\n{ret}\n\
             .globl _dead\n.private_extern _dead\n_dead: ret\n\
             .section __LD,__compact_unwind,regular,debug\n.p2align 3\n\
             .quad _live\n.long 0x400\n.long {live}\n.quad 0, 0\n\
             .quad _dead\n.long 0x7f0\n.long {dead}\n.quad 0, 0\n\
             .subsections_via_symbols\n"
        );
        let object =
            t.compile(&["clang", "-target", &format!("{arch}-apple-macos11")], &format!("{arch}.s"), &source, &[]);
        extern_function_fields(&object);
        let image = t.link_to_ok(&format!("{arch}.dylib"), &[&object], &["-dylib", "-dead_strip", "-arch", arch]);
        let live_at = sym_addr(&image, "_live");
        let info = objdump(&["--macho", "--unwind-info"], &image);
        let entries: Vec<(u64, u32)> = info
            .lines()
            .filter_map(|line| {
                let rest = line.split("function offset=").nth(1).filter(|_| line.contains("encoding"))?;
                let offset = u64::from_str_radix(rest.get(2..10)?, 16).ok()?;
                let encoding = rest.split("=0x").nth(1)?.get(..8)?;
                Some((offset, u32::from_str_radix(encoding, 16).ok()?))
            })
            .collect();
        assert!(entries.contains(&(live_at, live)), "{arch}: no entry for _live in {info}");
        for (offset, encoding) in entries {
            assert!(
                offset >= live_at
                    && (encoding == live || encoding == 0)
                    && (encoding != 0 || offset >= live_at + 0x400),
                "{arch}: stray unwind entry ({offset:#x}, {encoding:#x}) in {info}"
            );
        }
    }
}

/// The unwind entries `--unwind-info` lists, as (image offset, encoding).
fn unwind_entries(image: &std::path::Path) -> Vec<(u64, u32)> {
    let info = objdump(&["--macho", "--unwind-info"], image);
    info.lines()
        .filter_map(|line| {
            let rest = line.split("function offset=").nth(1).filter(|_| line.contains("encoding"))?;
            let offset = u64::from_str_radix(rest.get(2..10)?, 16).ok()?;
            let encoding = rest.split("=0x").nth(1)?.get(..8)?;
            Some((offset, u32::from_str_radix(encoding, 16).ok()?))
        })
        .collect()
}

/// A losing weak copy a local label keeps is placed at the winner's
/// address, but only the winner's record describes the code there: ld64
/// drops the loser with its unwind info. Taking the loser's frameless,
/// shorter record left the winner's frame unwound wrongly and its tail
/// without unwind info.
#[test]
fn a_losing_weak_copy_leaves_the_winner_its_unwind_record() {
    let Some(t) = Md::with_tools() else { return };
    let weak = ".text\n.globl _hook\n.weak_definition _hook\n.p2align 2\n_hook:\nhook_local:\n\
                .cfi_startproc\nret\n.cfi_endproc\n\
                .globl _use_a\n.p2align 2\n_use_a:\n.cfi_startproc\nb hook_local\n.cfi_endproc\n\
                .subsections_via_symbols\n";
    let strong = ".text\n.globl _hook\n.p2align 2\n_hook:\n.cfi_startproc\n\
                  stp x29, x30, [sp, #-16]!\nmov x29, sp\n.cfi_def_cfa w29, 16\n\
                  .cfi_offset w30, -8\n.cfi_offset w29, -16\nnop\nnop\nnop\n\
                  ldp x29, x30, [sp], #16\nret\n.cfi_endproc\n\
                  .globl _main\n.p2align 2\n_main:\n.cfi_startproc\nret\n.cfi_endproc\n\
                  .subsections_via_symbols\n";
    let compile = |name: &str, source: &str| t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &[]);
    let (weak, strong) = (compile("weak.s", weak), compile("strong.s", strong));
    for (name, order) in [("weak-first", [weak.as_path(), &strong]), ("strong-first", [strong.as_path(), &weak])] {
        // A dylib, based at 0: its addresses are the entries' offsets.
        let image = t.link_to_ok(name, &order, &["-dylib", "-arch", "arm64"]);
        let (hook, main) = (sym_addr(&image, "_hook"), sym_addr(&image, "_main"));
        let entries = unwind_entries(&image);
        // _hook's frame-based record covers it up to _main.
        let covering: Vec<_> = entries.iter().filter(|&&(offset, _)| (hook..main).contains(&offset)).collect();
        assert_eq!(covering, [&(hook, 0x0400_0000)], "{name}: {entries:x?}");
    }
}
