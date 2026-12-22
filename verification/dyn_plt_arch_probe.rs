//! Exercise the production writers on nonzero slots, both signs of a
//! PC-relative displacement, carry boundaries, and optional stub policies.
#[path = "../crates/bald-test-support-output-section/src/lib.rs"]
mod support;

use bald_address_domains::FileOffset;
use bald_elf_ppc64::{V2, V2Be, plt_header_size, v1_plt_header_size};
use bald_elf_types::Arch;
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_merge_types::OutputSection;
use bald_layout_types::DynsymMap;
use bald_output_plt::*;
use bald_output_plt_ppc64::{self as ppc, PltSections};
use bald_parallel_write::image::ImageMut;

fn section(offset: u64, addr: u64) -> OutputSection {
    OutputSection { offset: FileOffset::new(offset), ..support::section(b"", 0, 1, 512, 1, addr) }
}

fn main() {
    use Arch::*;
    let ids = [GlobalId::from_u32(4), GlobalId::from_u32(1), GlobalId::from_u32(3)];
    let mut map = DynsymMap::default();
    for (i, id) in ids.iter().enumerate() {
        map.insert(*id, DynamicSymbolId::from_u32((9 - i) as u32));
    }
    let symbols = PltSymbols { symbols: &ids, dynsym_map: &map };
    let pc = 0x4000_0ff0u64;
    for got in [0x2000_07e8, 0x3000_0800, 0x3fff_fff8, 0x4000_17f8, 0x4000_1800, 0x4fff_ffe8] {
        let plt = section(0, pc);
        let gp = section(512, got);
        let rp = section(1024, got + 4096);
        for arch in [
            X86,
            Riscv32,
            Riscv32Be,
            Riscv64,
            Riscv64Be,
            LoongArch32,
            LoongArch64,
            Aarch64,
            Aarch64Be,
            Arm,
            ArmBe,
            Sh4,
            Sh4Be,
            Ppc32,
            Ppc64,
            Ppc64Be,
            Ppc64V1,
            Sparc64,
            M68k,
            S390x,
        ] {
            let mut bytes = [0; 1536];
            let mut out = ImageMut::new(&mut bytes);
            let v1 = arch == Ppc64V1;
            let header = if v1 { v1_plt_header_size(3) } else { plt_header_size(3) };
            let toc = pc + 0x8000;
            let sections = PltSections {
                plt: &plt,
                got_plt: &gp,
                rela_plt: &rp,
                header_size: header,
                got_addr: pc,
                power10: true,
                canonical_plts: None,
            };
            match arch {
                X86 => write_plt_i386(&mut out, symbols, &plt, &gp, &rp, true, true).unwrap(),
                Riscv32 | Riscv32Be | Riscv64 | Riscv64Be => {
                    write_plt_riscv64(&mut out, arch, symbols, false, &plt, &gp, &rp).unwrap()
                }
                LoongArch32 | LoongArch64 => write_plt_loongarch(&mut out, arch, symbols, &plt, &gp, &rp).unwrap(),
                Aarch64 | Aarch64Be => {
                    write_plt_aarch64(&mut out, symbols, [&plt, &gp, &rp], (true, true), true, |_, _| true)
                }
                Arm | ArmBe => write_plt_arm(&mut out, symbols, &plt, &gp, &rp, arch == ArmBe, true).unwrap(),
                Sh4 | Sh4Be => write_plt_sh4(&mut out, symbols, [&plt, &gp, &rp], 28, true, arch == Sh4Be).unwrap(),
                Ppc32 => write_plt_ppc32(&mut out, symbols, &plt, &gp, &rp, 0).unwrap(),
                Ppc64 => ppc::write_plt::<V2>(&mut out, &ids, &map, sections),
                Ppc64Be => ppc::write_plt::<V2Be>(&mut out, &ids, &map, sections),
                Ppc64V1 => ppc::v1::write_plt(&mut out, &ids, &map, sections),
                Sparc64 => write_plt_sparc64(&mut out, symbols, &plt, &rp),
                M68k => write_plt_m68k(&mut out, symbols, &plt, &gp, &rp).unwrap(),
                S390x => write_plt_s390x(&mut out, symbols, &plt, &gp, &rp),
                _ => unreachable!(),
            }
            let width = arch.word_size() as usize;
            let stride = arch.reloc_entry_size() as usize;
            for i in 0..3usize {
                let data = &bytes[1024 + i * stride..];
                let little = |start| {
                    let mut bytes = [0u8; 8];
                    bytes[..width].copy_from_slice(&data[start..start + width]);
                    u64::from_le_bytes(bytes)
                };
                let site = little(0);
                let shift = if width == 4 { 8 } else { 32 };
                let jump = bald_elf_arch_dynamic::r_jump_slot(arch);
                assert_eq!(little(width), ((9 - i as u64) << shift) | u64::from(jump));
                let (start, size, unit) = match arch {
                    X86 => (16 + 32 * i, 32, 1),
                    Arm | ArmBe => (20 + 20 * i, 20, 4),
                    Aarch64 | Aarch64Be => (32 + 24 * i, 24, 4),
                    Ppc32 => (64 + 36 * i + 16, 8, 4),
                    Ppc64 | Ppc64Be | Ppc64V1 => (header as usize + 16 * i, 16, 4),
                    Sparc64 => (128 + 32 * i, 8, 4),
                    Sh4 | Sh4Be => (28 + 28 * i, 28, 2),
                    M68k => (18 + 14 * i, 14, 1),
                    S390x => (32 + 32 * i, 32, 1),
                    _ => (32 + 16 * i, 16, 4),
                };
                print!("{arch:?} {i} {pc} {got} {toc} {site} {}", pc + start as u64);
                for chunk in bytes[start..start + size].chunks_exact(unit) {
                    let mut v = 0u64;
                    for (j, &b) in chunk.iter().enumerate() {
                        let k =
                            if matches!(arch, Ppc32 | Ppc64Be | Ppc64V1 | Sparc64 | Sh4Be) { unit - 1 - j } else { j };
                        v |= u64::from(b) << (8 * k);
                    }
                    print!(" {v}");
                }
                println!();
            }
        }
    }

    // Force the short writer's far-immediate search with placements
    // outside its 28-bit fast path. Both byte orders use ARM instructions.
    for big in [false, true] {
        for off in [0x1110_f0ec, 0x1000_0000, 0x8000_0004, 0xffff_fff0, 0x4100_0f00] {
            let plt = section(0, pc);
            let slot = (pc + 32 + off) & 0xffff_ffff;
            let gp = section(512, slot - 12);
            let rp = section(1024, pc + 4096);
            let mut out = [0; 1536];
            let one = PltSymbols { symbols: &ids[..1], dynsym_map: &map };
            write_plt_arm(&mut ImageMut::new(&mut out), one, &plt, &gp, &rp, big, false).unwrap();
            let site = u32::from_le_bytes(out[1024..1028].try_into().unwrap());
            assert_eq!(u64::from(site), slot);
            print!("ArmFar 0 {pc} {} 0 {site} {}", gp.addr, pc + 20);
            for word in out[20..36].chunks_exact(4) {
                print!(" {}", u32::from_le_bytes(word.try_into().unwrap()));
            }
            println!();
        }
    }
}
