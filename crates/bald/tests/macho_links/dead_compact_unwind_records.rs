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

/// A hand-written `__eh_frame` that ends in its own zero terminator, or
/// whose size the next input's alignment rounds up, leaves no zero word
/// between inputs, in a final link or `-r`: a reader walking the section
/// stops at the first zero length, losing every later object's frames
/// (libunwind does, for a DWARF-mode function whose FDE offset overflows
/// the compact unwind hint).
#[test]
fn eh_frame_inputs_leave_no_terminator_between_them() {
    let Some(t) = Md::with_tools() else { return };
    let frames = |name: &str, function: &str, align: u32, terminator: bool| {
        let source = format!(
            ".text\n.globl {function}\n.p2align 2\n{function}: ret\n\
             .section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n.p2align {align}\n\
             Lcie: .long Lcie_end-Lcie_start\nLcie_start: .long 0\n.byte 1\n.asciz \"zR\"\n\
             .byte 1, 0x78, 30, 1, 0x10, 0x0c, 0x1f, 0x00\nLcie_end:\n\
             Lfde: .long Lfde_end-Lfde_start\nLfde_start: .long Lfde_start-Lcie\n.quad {function}-.\n.quad 4\n\
             .byte 0, 0, 0, 0, 0, 0, 0, 0\nLfde_end:\n{}.subsections_via_symbols\n",
            if terminator { ".long 0\n" } else { "" }
        );
        t.cc(name, &source)
    };
    let inputs = [
        frames("ended.s", "_ended", 2, true),
        frames("short.s", "_short", 2, false),
        frames("aligned.s", "_aligned", 3, false),
    ];
    let inputs: Vec<&std::path::Path> = inputs.iter().map(|path| path.as_path()).collect();
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"];
    let image = t.link_to_ok("frames.dylib", &inputs, &[&base[..], &["-dylib"]].concat());
    let partial = t.link_to_ok("frames.o", &inputs, &[&base[..], &["-r"]].concat());
    for output in [image, partial] {
        let bytes = std::fs::read(&output).unwrap();
        let eh = macho_sections(&bytes).1.into_iter().find(|s| s.name == "__eh_frame").unwrap();
        let section = &bytes[eh.file_offset as usize..][..eh.size as usize];
        let (mut at, mut records) = (0, 0);
        while at + 4 <= section.len() {
            let length = Le::get_at::<u32>(section, at) as usize;
            assert_ne!(length, 0, "{}: a zero word at {at:#x} of {:#x}", output.display(), section.len());
            at += 4 + length;
            records += 1;
        }
        // A CIE and an FDE per input.
        assert!(records >= 6, "{}: {records} records", output.display());
    }
}

/// Zeros before or between the records of one object do not hide what follows, its own
/// frames or a later object's, in a final link or `-r`. ld64.lld drops the
/// records after them, so that their functions do not unwind.
#[test]
fn zeros_among_an_objects_frames_hide_no_later_frame() {
    let Some(t) = Md::with_tools() else { return };
    let cie = |k: u32| {
        format!(
            "Lcie{k}: .long 20\n.long 0\n.byte 1\n.asciz \"zR\"\n.byte 1, 0x78, 30, 1, 0x10, 0xc, 31, 0\n\
             .p2align 3\n"
        )
    };
    let fde = |name: &str, k: u32| {
        format!(".long 28\nLp{k}: .long Lp{k}-Lcie{k}\n.quad {name}-.\n.quad 8\n.byte 0, 0x44, 0xe, 16\n.p2align 3\n")
    };
    let object = |file: &str, names: [&str; 2], before: &str, between: &str| {
        let mut source = String::from(".text\n");
        for name in names {
            source += &format!(".globl {name}\n.p2align 2\n{name}: nop\nret\n");
        }
        source += ".section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n.p2align 3\n";
        source += &(before.to_owned() + &cie(0) + &fde(names[0], 0) + between + &cie(1) + &fde(names[1], 1));
        t.cc(file, &(source + ".subsections_via_symbols\n"))
    };
    let inputs = [
        object("split.s", ["_a", "_b"], "", ".quad 0\n"),
        object("late.s", ["_c", "_d"], ".quad 0\n", ""),
        object("both.s", ["_e", "_f"], ".quad 0\n", ".quad 0\n"),
        object("plain.s", ["_g", "_h"], "", ""),
    ];
    let inputs: Vec<&std::path::Path> = inputs.iter().map(|path| path.as_path()).collect();
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"];
    let image = t.link_to_ok("split.dylib", &inputs, &[&base[..], &["-dylib"]].concat());
    let split = t.link_to_ok("alone.dylib", &inputs[..1], &[&base[..], &["-dylib"]].concat());
    let late = t.link_to_ok("late.dylib", &inputs[1..], &[&base[..], &["-dylib"]].concat());
    let partial = t.link_to_ok("split.o", &inputs, &[&base[..], &["-r"]].concat());
    for (output, functions) in [(&image, 8), (&split, 2), (&late, 6), (&partial, 8)] {
        let bytes = std::fs::read(output).unwrap();
        let eh = macho_sections(&bytes).1.into_iter().find(|s| s.name == "__eh_frame").unwrap();
        let section = &bytes[eh.file_offset as usize..][..eh.size as usize];
        let (mut at, mut found) = (0, 0);
        while at + 4 <= section.len() {
            let length = Le::get_at::<u32>(section, at) as usize;
            assert_ne!(length, 0, "{}: a zero word at {at:#x}", output.display());
            found += usize::from(Le::get_at::<u32>(section, at + 4) != 0);
            at += 4 + length;
        }
        assert_eq!(found, functions, "{}", output.display());
    }
    let entries = unwind_entries(&image);
    for name in ["_a", "_b", "_c", "_d", "_e", "_f", "_g", "_h"] {
        let at = sym_addr(&image, name);
        assert!(entries.iter().any(|&(offset, encoding)| offset == at && encoding >> 24 == 3), "{name}: {entries:x?}");
    }
}

/// An assembler can leave a function's length (here because of the alignment
/// after it) in `__eh_frame` to the linker,
/// as the distance between two symbols. The room for `__unwind_info` must not
/// depend on the field before that.
#[test]
fn an_unwind_record_can_have_a_relocated_length() {
    let Some(t) = Md::with_tools() else { return };
    let object = |file: &str, [first, second]: [&str; 2]| {
        t.cc(
            file,
            &format!(
                ".text\n.globl {first}\n.p2align 2\n{first}: nop\nret\n.globl {second}\n.p2align 2\n{second}: nop\nret\nLend:\n\
                 .section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n.p2align 3\n\
                 Lcie: .long 20\n.long 0\n.byte 1\n.asciz \"zR\"\n.byte 1, 0x78, 30, 1, 0x10, 0xc, 31, 0\n.p2align 3\n\
                 .long 28\nLp0: .long Lp0-Lcie\n.quad {first}-.\n.quad {second}-{first}\n.byte 0, 0x44, 0xe, 16\n.p2align 3\n\
                 .long 28\nLp1: .long Lp1-Lcie\n.quad {second}-.\n.quad Lend-{second}\n.byte 0, 0x44, 0xe, 16\n.p2align 3\n\
                 .subsections_via_symbols\n"
            ),
        )
    };
    let inputs = [object("one.s", ["_a", "_b"]), object("two.s", ["_c", "_d"])];
    let inputs: Vec<&std::path::Path> = inputs.iter().map(|path| path.as_path()).collect();
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "-dylib"];
    let image = t.link_to_ok("lengths.dylib", &inputs, &base);
    let entries = unwind_entries(&image);
    for name in ["_a", "_b", "_c", "_d"] {
        let at = sym_addr(&image, name);
        assert!(entries.iter().any(|&(offset, encoding)| offset == at && encoding >> 24 == 3), "{name}: {entries:x?}");
    }
}

/// For x86-64, an assembler pairs a section with a function's symbol in a record
/// of `__eh_frame`. Each function still counts for the size of `__unwind_info`.
#[test]
fn an_unwind_record_can_pair_a_section_with_a_symbol() {
    let Some(t) = Md::with_tools() else { return };
    let names = ["_a", "_b", "_c"];
    let mut source = String::from(".text\n");
    for name in names {
        source += &format!(".globl {name}\n.p2align 4\n{name}: pushq %rbp\nmovq %rsp, %rbp\npopq %rbp\nretq\n");
    }
    source += ".section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n.p2align 3\n\
               Lcie: .long 20\n.long 0\n.byte 1\n.asciz \"zR\"\n.byte 1, 0x78, 16, 1, 0x10, 0xc, 7, 8, 0x90, 1\n.p2align 3\n";
    for (k, name) in names.iter().enumerate() {
        source += &format!(
            ".long 28\nLp{k}: .long Lp{k}-Lcie\n.quad {name}-.\n.quad 6\n.byte 0, 0x44, 0xe, 16\n.p2align 3\n"
        );
    }
    let object = t.compile(
        &["clang", "-target", "x86_64-apple-macos11"],
        "pair.s",
        &(source + ".subsections_via_symbols\n"),
        &[],
    );
    let image = t.link_to_ok("pair.dylib", &[&object], &["-dylib", "-arch", "x86_64"]);
    let entries = unwind_entries(&image);
    for name in names {
        let at = sym_addr(&image, name);
        assert!(entries.iter().any(|&(offset, encoding)| offset == at && encoding >> 24 == 4), "{name}: {entries:x?}");
    }
}

/// `ld -r` output names a global function's record by symbol. Merging two
/// such objects, the losing weak copy's record must go with its body: kept,
/// it named the winner, and its shorter extent cut the winner's unwind
/// info short (the frameless loser here ended it at `_hook + 4`).
#[test]
fn relocatable_merge_drops_a_losing_copys_record_named_by_symbol() {
    let Some(t) = Md::with_tools() else { return };
    let framed = ".text\n.globl _hook\n.weak_definition _hook\n.p2align 2\n_hook:\n.cfi_startproc\n\
                  stp x29, x30, [sp, #-16]!\nmov x29, sp\n.cfi_def_cfa w29, 16\n\
                  .cfi_offset w30, -8\n.cfi_offset w29, -16\nbl _ext\nldp x29, x30, [sp], #16\nret\n.cfi_endproc\n\
                  .globl _use_a\n.p2align 2\n_use_a:\n.cfi_startproc\nb _hook\n.cfi_endproc\n\
                  .subsections_via_symbols\n";
    let frameless = ".text\n.globl _hook\n.weak_definition _hook\n.p2align 2\n_hook:\n.cfi_startproc\nret\n\
                     .cfi_endproc\n.globl _use_b\n.p2align 2\n_use_b:\n.cfi_startproc\nb _hook\n.cfi_endproc\n\
                     .subsections_via_symbols\n";
    let main = ".text\n.globl _ext\n.p2align 2\n_ext: ret\n.subsections_via_symbols\n";
    let compile = |name: &str, source: &str| t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &[]);
    let (framed, frameless, main) =
        (compile("framed.s", framed), compile("frameless.s", frameless), compile("main.s", main));
    extern_function_fields(&framed);
    extern_function_fields(&frameless);
    let merged = t.link_to_ok("merged.o", &[&framed, &frameless], &["-r", "-arch", "arm64"]);
    let image = t.link_to_ok("merged.dylib", &[&merged, &main], &["-dylib", "-arch", "arm64"]);
    let hook = sym_addr(&image, "_hook");
    let entries = unwind_entries(&image);
    let covering: Vec<_> = entries.iter().filter(|&&(offset, _)| (hook..hook + 0x14).contains(&offset)).collect();
    assert_eq!(covering, [&(hook, 0x0400_0000)], "{entries:x?}");
}

/// When `-r` prunes an input's whole `__eh_frame` (its only frame was a
/// losing weak copy's), that input's section-start label must go too: left
/// at the end of the output section, ld64.lld refused the object ("symbol
/// at misaligned offset").
#[test]
fn relocatable_merge_drops_labels_of_a_pruned_eh_frame() {
    let Some(t) = Md::with_tools() else { return };
    let source = |escape: &str, body: &str, user: &str| {
        format!(
            ".text\n.globl _hook\n.weak_definition _hook\n.p2align 2\n_hook:\n.cfi_startproc\n\
             .cfi_escape 0x2e, {escape}\n{body}\n.cfi_endproc\n\
             .globl {user}\n.p2align 2\n{user}:\nb _hook\n.subsections_via_symbols\n"
        )
    };
    let compile = |name: &str, source: &str| t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &[]);
    let first = compile("first.s", &source("0x10", "nop\nret", "_use_a"));
    let second = compile("second.s", &source("0x20", "ret", "_use_b"));
    let merged = t.link_to_ok("pruned.o", &[&first, &second], &["-r", "-arch", "arm64"]);
    let bytes = std::fs::read(&merged).unwrap();
    let sections = macho_sections(&bytes).1;
    let ordinal = sections.iter().position(|s| s.name == "__eh_frame").expect("no __eh_frame");
    let frames = &sections[ordinal];
    for symbol in symbol_table(&bytes) {
        if symbol.n_type & 0x0e == 0x0e && usize::from(symbol.n_sect) == ordinal + 1 {
            assert!(
                symbol.n_value < frames.address + frames.size,
                "{} at {:#x} is past __eh_frame ({:#x}+{:#x})",
                symbol.name,
                symbol.n_value,
                frames.address,
                frames.size
            );
        }
    }
}

/// `__unwind_info`'s size, and the bytes its pages encode.
fn unwind_info_use(image: &std::path::Path) -> (usize, usize) {
    let bytes = std::fs::read(image).unwrap();
    let section = macho_sections(&bytes).1.into_iter().find(|s| s.name == "__unwind_info").unwrap();
    let info = &bytes[section.file_offset as usize..][..section.size as usize];
    let word = |at: usize| Le::get_at::<u32>(info, at) as usize;
    let half = |at: usize| usize::from(Le::get_at::<u16>(info, at));
    let (common, personalities, index, index_count) = (word(8), word(16), word(20), word(24));
    let lsdas = (word(index + 12 * (index_count - 1) + 8) - word(index + 8)) / 8;
    let pages: usize = (0..index_count - 1)
        .map(|page| {
            let at = word(index + 12 * page + 4);
            match word(at) {
                2 => 8 + 8 * half(at + 6),
                3 => 12 + 4 * half(at + 6) + 4 * half(at + 10),
                kind => panic!("page kind {kind}"),
            }
        })
        .sum();
    (section.size as usize, 28 + 4 * common + 4 * personalities + 12 * index_count + 8 * lsdas + pages)
}

/// Every function rustc emits has a compact-unwind record and an FDE, and
/// one function's end is the next one's start. Discovery reserves two
/// entries for each record and two for each FDE, dead or not; with atoms
/// placed, `__unwind_info` takes only the entries it encodes, and the end
/// of each object's last function, which the image's end may drop.
#[test]
fn unwind_info_takes_only_the_entries_it_encodes() {
    let Some(t) = Md::with_tools() else { return };
    for (arch, frame, unframe) in [
        (
            "arm64",
            "stp x29, x30, [sp, #-16]!\n.cfi_def_cfa_offset 16\n.cfi_offset w30, -8\n.cfi_offset w29, -16\n\
             ldp x29, x30, [sp], #16\n",
            "",
        ),
        ("x86_64", "pushq %rbp\n.cfi_def_cfa_offset 16\n.cfi_offset %rbp, -16\npopq %rbp\n", ""),
    ] {
        let function = |name: &str, body: &str| {
            format!(".globl {name}\n.p2align 2\n{name}:\n.cfi_startproc\n{body}ret\n.cfi_endproc\n")
        };
        let source = format!(
            ".text\n{}{}{}{}.subsections_via_symbols\n",
            function("_framed", frame),
            function("_frameless", unframe),
            function("_dead", frame).replace(".globl _dead\n", ".globl _dead\n.private_extern _dead\n"),
            function("_last", frame),
        );
        let object = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            &format!("{arch}-frames.s"),
            &source,
            &["-femit-dwarf-unwind=always"],
        );
        let image =
            t.link_to_ok(&format!("{arch}-frames.dylib"), &[&object], &["-dylib", "-dead_strip", "-arch", arch]);
        let (size, used) = unwind_info_use(&image);
        assert!((used..=used + 8).contains(&size), "{arch}: __unwind_info reserves {size} bytes for {used} encoded");
        assert!(unwind_entries(&image).len() >= 3, "{arch}: {:?}", unwind_entries(&image));
    }
}

/// A gap that a section's alignment leaves can take the unwind entries past
/// what one compressed page spans: the space reserved must allow for it.
#[test]
fn unwind_info_has_room_for_functions_an_alignment_gap_apart() {
    let Some(t) = Md::with_tools() else { return };
    let source = |align: u32| {
        let mut source = String::new();
        for (section, first, align) in [("__text", 0, 2), ("__far", 200, align)] {
            source += &format!(".section __TEXT,{section},regular,pure_instructions\n.p2align {align}\n");
            for k in first..first + 200 {
                source += &format!(
                    ".globl _f{k}\n_f{k}:\n.cfi_startproc\nsub sp, sp, #16\n.cfi_def_cfa_offset {}\nret\n.cfi_endproc\n",
                    16 + 16 * (k % 2)
                );
            }
        }
        source + ".subsections_via_symbols\n"
    };
    for (name, align, flags) in
        [("input", 24, &[][..]), ("option", 2, &["-sectalign", "__TEXT", "__far", "0x1000000"][..])]
    {
        let object = t.compile(&["clang", "-target", "arm64-apple-macos11"], &format!("{name}.s"), &source(align), &[]);
        let image = t.link_to_ok(name, &[&object], &[&["-dylib"], flags].concat());
        let entries = unwind_entries(&image);
        for k in [0, 199, 200, 399] {
            let at = sym_addr(&image, &format!("_f{k}"));
            assert!(entries.iter().any(|&(offset, encoding)| offset == at && encoding != 0), "{name}: _f{k}");
        }
    }
}

/// Frames after a zero terminator within one object's `__eh_frame` are
/// read, and dropped with their functions, as those before it are.
#[test]
fn frames_after_a_terminator_within_an_object_are_read() {
    let Some(t) = Md::with_tools() else { return };
    let mut source = String::from(".text\n.p2align 2\n");
    for k in 0..20 {
        source += &format!(".globl _f{k}\n.private_extern _f{k}\n_f{k}:\nLb{k}: .space 16\n");
    }
    source += ".globl _entry\n_entry: bl _f0\nbl _f7\nret\n";
    source += ".section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n.p2align 3\n";
    let cie = |k: u32| {
        format!(
            "Lcie{k}: .long 20\n.long 0\n.byte 1\n.asciz \"zR\"\n.uleb128 1\n.sleb128 -8\n.byte 30\n.uleb128 1\n\
             .byte 0x10, 0xc, 31, 0\n.p2align 3\n"
        )
    };
    source += &cie(0);
    for k in 0..20 {
        if k == 1 {
            source += &format!(".quad 0\n{}", cie(1));
        }
        source += &format!(".long 28\nLp{k}: .long Lp{k}-Lcie{}\n.quad Lb{k}-.\n.quad 16\n.quad 0\n", u32::from(k > 0));
    }
    source += ".subsections_via_symbols\n";
    let object = t.compile(&["clang", "-target", "arm64-apple-macos11"], "frames.s", &source, &[]);
    for (name, flags, live) in
        [("all", &["-dylib"][..], &[0, 1, 7, 19][..]), ("stripped", &["-dylib", "-dead_strip"][..], &[0, 7][..])]
    {
        let image = t.link_to_ok(name, &[&object], flags);
        let entries = unwind_entries(&image);
        for k in live {
            let at = sym_addr(&image, &format!("_f{k}"));
            let entry = entries.iter().find(|entry| entry.0 == at);
            assert!(entry.is_some_and(|entry| entry.1 >> 24 == 3), "{name}: _f{k} {entries:x?}");
        }
        let frames = bald_test_support_macho::image::section_size(&image, "__eh_frame");
        assert_eq!(frames < 200, name == "stripped", "{name}: {frames} bytes of frames");
    }
}
