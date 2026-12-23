//! Exercise the actual sort, coverage guard and byte-swapping path.
use bald_elf_abi::Sym;
use bald_elf_arch_dynamic::{r_abs64, r_irelative, r_relative};
use bald_elf_byteorder::{Class, swap_records};
use bald_elf_types::Arch;
use bald_output_record_copy::coverage::check_end;
use bald_output_reloc_order::sort;
use bald_par::Par;
use std::io::Write;

fn symbol(st_info: u8, st_shndx: u16) -> Sym {
    Sym { st_name: 0, st_info, st_shndx, st_other: 0, st_value: 0, st_size: 0 }
}

fn main() {
    let root = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    let syms = [symbol(0, 0), symbol(17, 1), symbol(26, 0), symbol(26, 1), symbol(42, 0xfff1)];
    let mut results = std::fs::File::create(root.join("rust")).unwrap();
    Par::enter(|par| {
        for arch in [
            Arch::X86_64,
            Arch::X86,
            Arch::Aarch64,
            Arch::Aarch64Be,
            Arch::Arm,
            Arch::ArmBe,
            Arch::Riscv64,
            Arch::Riscv64Be,
            Arch::Riscv32,
            Arch::Riscv32Be,
            Arch::Sh4,
            Arch::Sh4Be,
            Arch::S390x,
            Arch::LoongArch64,
            Arch::LoongArch32,
            Arch::Ppc64,
            Arch::Ppc64Be,
            Arch::Ppc64V1,
            Arch::Ppc32,
            Arch::Sparc64,
            Arch::M68k,
        ] {
            let word = arch.word_size() as usize;
            let class = Class::of(arch.is_32bit());
            let fields = if arch.uses_rela() { class.rela } else { class.rel };
            let step = arch.reloc_entry_size() as usize;
            let mut raw = Vec::new();
            for i in 0..55u64 {
                let mut symbol = i % 6;
                let site = (i * 19 % 13) * 8;
                let ty = match i % 7 {
                    0 => r_irelative(arch),
                    1 if word == 8 => 1044,
                    2 => {
                        symbol = 0;
                        r_relative(arch)
                    }
                    _ => r_abs64(arch),
                };
                let info = symbol << (if word == 4 { 8 } else { 32 }) | u64::from(ty);
                for x in [site, info, i].iter().take(step / word) {
                    raw.extend_from_slice(&x.to_le_bytes()[..word]);
                }
            }
            for lld in [false, true] {
                for combine in [false, true] {
                    let mut rows = raw.clone();
                    sort(par, &mut rows, arch, &syms, lld, combine);
                    let mut again = rows.clone();
                    sort(par, &mut again, arch, &syms, lld, combine);
                    assert_eq!(rows, again);
                    if arch.big_endian() {
                        swap_records(par, &mut rows, fields);
                    }
                    results.write_all(&rows).unwrap();
                }
            }
            for (start, count, end) in
                [(24, 55, 24 + step * 55), (10, 55, 10 + step * 54), (12, u64::MAX, 99), (u64::MAX, 1, 0), (0, 0, 0)]
            {
                let status = check_end((start, count, step), end);
                let code = match status {
                    Ok(()) => 0,
                    Err(e) if e.to_string().contains("size overflows") => 1,
                    Err(e) if e.to_string().contains("end overflows") => 2,
                    Err(e) if e.to_string().contains("writer ended") => 3,
                    Err(e) => panic!("{e}"),
                };
                results.write_all(&[code]).unwrap();
            }
        }
        // Exercise multiple CHUNK ranges and the high-volume single-symbol
        // sort in addition to the direct per-run path.
        for n in [16383usize, 16384, 16385, 262145] {
            for simple in [false, true] {
                let mut rows: Vec<_> = (0..n as u64)
                    .map(|i| {
                        let kind = if simple { 8 } else { [37, 1, 8, 6][i as usize % 4] };
                        let sym = if simple || kind == 8 || kind == 37 { 0 } else { i % 3 + 1 };
                        [(i * 61733) % 997, sym << 32 | kind, i]
                    })
                    .collect();
                let mut bytes: Vec<_> = rows.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
                sort(par, &mut bytes, Arch::X86_64, &syms, true, true);
                rows.sort_by_key(|[site, info, _]| {
                    let category = match *info as u32 {
                        8 => 0,
                        37 => 3,
                        // The table's one defined IFUNC.
                        _ if info >> 32 == 3 => 2,
                        _ => 1,
                    };
                    (category, info >> 32, *site)
                });
                assert!(bytes.into_iter().eq(rows.iter().flatten().flat_map(|x| x.to_le_bytes())));
            }
        }
    });
}
