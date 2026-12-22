//! Replay the actual generic writer and output byte order pass.
use bald_elf_abi::{Elf32RangeError, Rela};
use bald_elf_byteorder::{Class, swap_records};
use bald_elf_types::Arch;
use bald_output_plt::put_reloc;
use bald_par::Par;
use bald_parallel_write::image::ImageMut;

fn main() {
    let names = [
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
    ];
    Par::enter(|par| {
        for a in names {
            let class = Class::of(a.is_32bit());
            let fields = if a.uses_rela() { class.rela } else { class.rel };
            for (site, sym, op) in [
                (0, 0, 0),
                (0xffff_ffff, 0xff_ffff, 0xff),
                (12345, 4321, 67),
                (u64::MAX, 1 << 24, 256),
                (1 << 32, 1, 256),
                (1 << 32, 0, 18),
                (u64::MAX, u32::MAX, u32::MAX),
            ] {
                for addend in [i64::MIN, -2147483649, -2147483648, -1, 0, 2147483648, 4294967295, 4294967296, i64::MAX]
                {
                    let mut out = [0xa5u8; 32];
                    let mut end = 3;
                    let info = (u64::from(sym) << 32) | u64::from(op);
                    let r = Rela { r_offset: site, r_info: info, r_addend: addend };
                    let status = match put_reloc(&mut ImageMut::new(&mut out), a, None, &mut end, r) {
                        Ok(()) => 0,
                        Err(e) if e == Elf32RangeError::new("relocation symbol index") => 1,
                        Err(e) if e == Elf32RangeError::new("relocation type") => 2,
                        Err(e) if e == Elf32RangeError::new("relocation offset") => 3,
                        Err(e) if e == Elf32RangeError::new("relocation addend") => 4,
                        Err(e) => panic!("unexpected error {e}"),
                    };
                    if a.big_endian() {
                        swap_records(par, &mut out[3..end], fields);
                    }
                    print!("{a:?} {site} {info} {addend} {status} {end}");
                    for byte in out {
                        print!(" {byte}");
                    }
                    println!();
                }
            }
        }
    });
}
