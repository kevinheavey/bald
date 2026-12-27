#![cfg(target_os = "linux")]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::{bald_ok, read_at_va, readelf_stdout, sym_addr};
use std::fmt::Write;
use std::process::Command;

/// GNU ld 2.44 ignores the GOT8O addend even for overflow. Its three
/// reserved words leave 29 reachable slots. Bald reserves one, leaving 31.
#[test]
fn m68k_got8o_slot_reach() {
    let Some(t) = TestDir::with_tools(&["m68k-linux-gnu-as", "llvm-nm", "readelf"]) else { return };
    let assemble = |name: &str, source: &str| {
        let src = t.write(name, source);
        let obj = src.with_extension("o");
        output_ok(Command::new("m68k-linux-gnu-as").arg("-o").arg(&obj).arg(src), name);
        obj
    };
    let mut defs = String::from(".data\n");
    for i in 0..32 {
        writeln!(defs, ".globl v{i}\n.type v{i},@object\n.size v{i},4\nv{i}: .long {i}").unwrap();
    }
    let data = assemble("data.s", &defs);
    let lib = t.path("lib.so");
    bald_ok(&lib, &["-shared"], &[&data]);
    let pad = assemble("pad.s", ".text\nnop\n");
    for (count, addends) in [(31, "0,-4,4"), (32, "-4")] {
        let mut source =
            String::from(".text\n.globl _start\n_start:\n lea (_GLOBAL_OFFSET_TABLE_@GOTPC,%pc),%a5\nfields:\n");
        for i in 0..count {
            writeln!(source, ".irp a,{addends}\n.reloc .,R_68K_GOT8O,v{i}+\\a\n.byte 0\n.endr").unwrap();
        }
        let obj = assemble("use.s", &source);
        let partial = t.path("partial.o");
        bald_ok(&partial, &["-r"], &[&pad, &obj]);
        for input in [&obj, &partial] {
            for (mode, dep) in [("-static", &data), ("-pie", &lib)] {
                let exe = t.path("out");
                if count == 32 {
                    let out = Command::new(bald_bfd_executable())
                        .args(["--no-fork", mode, "-o"])
                        .arg(&exe)
                        .arg(input)
                        .arg(dep)
                        .output()
                        .unwrap();
                    let err = String::from_utf8_lossy(&out.stderr);
                    assert!(!out.status.success() && err.contains("128 is not in [-128, 128)"), "{err}");
                    continue;
                }
                bald_ok(&exe, &[mode], &[input, dep]);
                let got = sym_addr(&exe, "_GLOBAL_OFFSET_TABLE_");
                let fields = read_at_va(&exe, sym_addr(&exe, "fields"), count * 3);
                let relocs = readelf_stdout(&["-rW"], &exe);
                let words = read_at_va(&exe, got, 128);
                let first = (mode == "-static").then(|| sym_addr(&exe, "v0"));
                for (i, &bytes) in fields.as_chunks::<3>().0.iter().enumerate() {
                    let d = usize::from(bytes[0]);
                    assert_eq!(bytes, [bytes[0]; 3]);
                    if let Some(base) = first {
                        assert_eq!(&words[d..d + 4], &(base as u32 + 4 * i as u32).to_be_bytes());
                    } else {
                        let name = format!("v{i}");
                        let line = relocs
                            .lines()
                            .find(|l| l.contains("R_68K_GLOB_DAT") && l.split_whitespace().nth(4) == Some(&name))
                            .unwrap();
                        assert_eq!(
                            got + d as u64,
                            u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
                        );
                    }
                }
            }
        }
    }
}
