//! Exercise startup, libc imports and loader writes with the driver-selected CRT.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::Replay;

fn hello(cc: &str, driver: &str, extra: &[&str]) -> Replay {
    let source = "#include <stdio.h>\nint main(void) { puts(\"Hello\"); }\n";
    let saved = hosted::link(cc, driver, source, extra, b"Hello\n");
    assert_eq!(saved.invocation.gcc_plugin.is_some(), cc == "gcc");
    assert_eq!(saved.invocation.driver == bald_validate_invocation::Driver::Lld, driver == "lld");
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(coverage.fields > 0 && coverage.frames > 0 && coverage.dynamic_fields > 0);
    saved
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn compiler_driven_dynamic_glibc() {
    for (cc, driver) in [("gcc", "bfd"), ("clang", "bfd"), ("clang", "lld")] {
        for pie in [false, true] {
            let flags = if pie { ["-fPIE", "-pie"] } else { ["-fno-pie", "-no-pie"] };
            let saved = hello(cc, driver, &flags);
            assert_eq!(saved.invocation.pie, pie);
        }
    }
}

#[test]
#[ignore = "requires GCC, Clang, glibc, Bald and the link_snapshot example"]
fn changed_libc_bindings_and_startup_hooks() {
    // Use a literal build ID to reach each semantic check after replay.
    for (cc, driver) in [("gcc", "bfd"), ("clang", "lld")] {
        let saved = hello(cc, driver, &["-fPIE", "-pie", "-Wl,--build-id=0x1234abcd"]);
        mutations(&saved);
    }
}

fn mutations(saved: &Replay) {
    let image = &saved.image;
    let out = bald_validate_elf::parse_pie(image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let symbol = |name: &[u8]| out.symbols.iter().position(|s| s.name == name).unwrap();
    let reject = |bad: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, bad).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason:?}, got {err}");
    };
    let change = |at: u64, reason: &str| {
        let mut bad = image.clone();
        bad[at as usize] ^= 1;
        reject(&bad, reason);
    };
    let dynamic = section(b".dynamic");
    let tag = |kind: u64| {
        let row = dynamic.data.as_chunks::<16>().0.iter().position(|r| r[..8] == kind.to_le_bytes()).unwrap();
        dynamic.offset + row as u64 * 16 + 8
    };
    change(tag(1), "DT_NEEDED");
    for kind in [12, 13, 25, 26, 27, 28] {
        change(tag(kind), "dynamic startup tags");
    }
    change(section(b".init").offset, "unrelocated byte");
    change(section(b".fini").offset, "unrelocated byte");
    let abi = section(b".note.ABI-tag");
    change(abi.offset + 20, "ABI tag");
    let stack = out.segments.iter().position(|p| p.kind == 0x6474_e551).unwrap();
    change(out.phoff + stack as u64 * 56 + 4, "PT_GNU_STACK");

    // An aligned, in-range hook agrees with the loader record, but not
    // with crtbegin's original R_X86_64_64 in .init_array.
    let init = section(b".init_array");
    let fini = section(b".fini_array");
    assert_ne!(init.data, fini.data);
    let relas = section(b".rela.dyn");
    let rows = relas.data.as_chunks::<24>().0;
    let row = rows.iter().position(|r| r[..8] == init.addr.to_le_bytes() && r[8..16] == 8u64.to_le_bytes()).unwrap();
    let addend = relas.offset + row as u64 * 24 + 16;
    change(addend, "rebase site or addend");
    let mut bad = image.clone();
    for at in [init.offset as usize, addend as usize] {
        bad[at..at + 8].copy_from_slice(&fini.data[..8]);
    }
    reject(&bad, "expected target");

    // Keep the entire set of GLOB_DAT sites and names, but swap which
    // import each slot binds. CRT code still addresses the original slots.
    let mut globals = rows
        .iter()
        .enumerate()
        .filter(|(_, r)| r[8..12] == 6u32.to_le_bytes())
        .map(|(i, _)| relas.offset as usize + 24 * i + 12);
    let (a, b) = (globals.next().unwrap(), globals.next().unwrap());
    let mut bad = image.clone();
    bad[a..a + 4].copy_from_slice(&image[b..b + 4]);
    bad[b..b + 4].copy_from_slice(&image[a..a + 4]);
    reject(&bad, "expected target");

    let symtab = section(b".symtab");
    let at = |name: &[u8]| symtab.offset + symbol(name) as u64 * 24;
    for name in [b"__dso_handle".as_slice(), b"__TMC_END__", b"_init", b"_fini"] {
        change(at(name) + 5, "wrong output definition");
    }
    change(at(b"__FRAME_END__") + 8, "missing local");
    change(at(b"_DYNAMIC") + 8, "CRT anchor");
    change(at(b"_GLOBAL_OFFSET_TABLE_") + 8, "CRT anchor");
    if saved.invocation.driver == bald_validate_invocation::Driver::Lld {
        change(at(b"__TMC_LIST__") + 8, "missing local");
        let note = out.segments.iter().position(|p| p.kind == 4 && p.offset == abi.offset).unwrap();
        assert_eq!(out.segments[note].filesz, abi.size + section(b".note.gnu.build-id").size);
        change(out.phoff + note as u64 * 56 + 40, "PT_NOTE");
    }

    // Redirect main's puts call to another well-formed PLT entry.
    let text = section(b".text");
    let main = out.symbols[symbol(b"main")];
    let start = text.offset + main.value - text.addr;
    change(start, "unrelocated byte");
    let plt = section(b".plt");
    let code = &image[start as usize..(start + main.size) as usize];
    let call = code
        .windows(5)
        .enumerate()
        .find(|(i, ins)| {
            let disp = i32::from_le_bytes(ins[1..].try_into().unwrap());
            let target = (main.value + *i as u64 + 5).wrapping_add_signed(i64::from(disp));
            ins[0] == 0xe8 && (plt.addr + 16..plt.addr + plt.size).contains(&target)
        })
        .unwrap()
        .0;
    let mut bad = image.clone();
    let site = start as usize + call + 1;
    let disp = i32::try_from(i128::from(plt.addr) - i128::from(main.value) - call as i128 - 5).unwrap();
    bad[site..site + 4].copy_from_slice(&disp.to_le_bytes());
    reject(&bad, "expected target");

    let sites = bald_validate_frames::initial_pc_sites(&out).unwrap();
    let (index, initial_pc) = sites[&plt.addr];
    change(out.sections[index].offset + initial_pc + 4, "wrong range");
}
