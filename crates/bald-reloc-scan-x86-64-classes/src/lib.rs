//! The x86-64 relocation scan's class bytes: for each relocation type,
//! under each combination of link options, what the scan must do with it.
use bald_elf_types::{
    R_X86_64_8, R_X86_64_16, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_CODE_4_GOTPC32_TLSDESC,
    R_X86_64_CODE_4_GOTPCRELX, R_X86_64_CODE_4_GOTTPOFF, R_X86_64_CODE_5_GOTPC32_TLSDESC, R_X86_64_CODE_5_GOTPCRELX,
    R_X86_64_CODE_5_GOTTPOFF, R_X86_64_CODE_6_GOTPC32_TLSDESC, R_X86_64_CODE_6_GOTPCRELX, R_X86_64_CODE_6_GOTTPOFF,
    R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_GOT32, R_X86_64_GOT64, R_X86_64_GOTOFF64, R_X86_64_GOTPC32,
    R_X86_64_GOTPC32_TLSDESC, R_X86_64_GOTPC64, R_X86_64_GOTPCREL, R_X86_64_GOTPCREL64, R_X86_64_GOTPCRELX,
    R_X86_64_GOTPLT64, R_X86_64_GOTTPOFF, R_X86_64_NONE, R_X86_64_PC8, R_X86_64_PC16, R_X86_64_PC32, R_X86_64_PC64,
    R_X86_64_PLT32, R_X86_64_PLTOFF64, R_X86_64_REX_GOTPCRELX, R_X86_64_SIZE32, R_X86_64_SIZE64, R_X86_64_TLSDESC_CALL,
    R_X86_64_TLSGD, R_X86_64_TLSLD, R_X86_64_TPOFF32, R_X86_64_TPOFF64,
};
pub const RC_KNOWN: u8 = 1 << 0;
pub const RC_ABS64: u8 = 1 << 1;
pub const RC_PIE_ABS: u8 = 1 << 2;
pub const RC_FULL: u8 = 1 << 3;
pub const RC_SYMBOL: u8 = 1 << 7;
pub const RK_SHIFT: u8 = 4;
pub const RK_NONE: u8 = 0;
pub const RK_DIRECT: u8 = 1;
pub const RK_ABSREF: u8 = 2;
pub const RK_PLTCALL: u8 = 3;
pub const RK_TLSERR: u8 = 4;
pub const RK_DTPOFF_SH: u8 = 5;
pub const RK_ABSDIRECT: u8 = 6;
pub const RK_SIZE: u8 = 7;
pub const RK_MASK: u8 = 7;
pub const fn build_rclass(pie: bool, shared: bool, symbols: bool, no_overflow: bool, absolute: bool) -> [u8; 256] {
    let mut classes = [0u8; 256];
    macro_rules! set {
        ($relocation:expr, $bits:expr, $kind:expr) => {
            classes[$relocation as usize] =
                $bits | RC_KNOWN | ($kind << RK_SHIFT) | if symbols { RC_SYMBOL } else { 0 };
        };
    }
    set!(R_X86_64_NONE, 0, RK_NONE);
    set!(R_X86_64_64, RC_ABS64, if shared { RK_ABSREF } else { RK_ABSDIRECT });
    let pc_relative = if pie && absolute { RC_FULL } else { 0 };
    set!(R_X86_64_PC32, pc_relative, RK_DIRECT);
    set!(R_X86_64_PLT32, pc_relative, RK_PLTCALL);
    set!(R_X86_64_PC64, pc_relative, RK_DIRECT);
    set!(R_X86_64_PC16, pc_relative, RK_DIRECT);
    set!(R_X86_64_PC8, pc_relative, RK_DIRECT);
    set!(R_X86_64_GOTPC32, 0, RK_DIRECT);
    set!(R_X86_64_GOTPC64, 0, RK_DIRECT);
    set!(R_X86_64_GOTOFF64, pc_relative, RK_DIRECT);
    set!(R_X86_64_PLTOFF64, pc_relative, RK_PLTCALL);
    let pie_absolute = if pie { RC_PIE_ABS } else { 0 };
    let absolute_direct = if shared { RK_DIRECT } else { RK_ABSDIRECT };
    set!(R_X86_64_32, pie_absolute, absolute_direct);
    set!(R_X86_64_32S, pie_absolute, absolute_direct);
    set!(R_X86_64_16, pie_absolute, RK_DIRECT);
    set!(R_X86_64_8, pie_absolute, RK_DIRECT);
    set!(R_X86_64_DTPOFF32, 0, if shared { RK_DTPOFF_SH } else { RK_TLSERR });
    set!(R_X86_64_DTPOFF64, 0, if shared { RK_DTPOFF_SH } else { RK_TLSERR });
    set!(R_X86_64_TPOFF32, if shared { RC_FULL } else { 0 }, RK_TLSERR);
    set!(R_X86_64_TPOFF64, if shared { RC_FULL } else { 0 }, RK_TLSERR);
    set!(R_X86_64_SIZE32, 0, RK_SIZE);
    set!(R_X86_64_SIZE64, 0, RK_SIZE);
    let full = [
        R_X86_64_GOT32,
        R_X86_64_GOT64,
        R_X86_64_GOTPCREL64,
        R_X86_64_GOTPLT64,
        R_X86_64_GOTPCREL,
        R_X86_64_GOTPCRELX,
        R_X86_64_REX_GOTPCRELX,
        R_X86_64_GOTTPOFF,
        R_X86_64_TLSGD,
        R_X86_64_TLSLD,
        R_X86_64_GOTPC32_TLSDESC,
        R_X86_64_TLSDESC_CALL,
        R_X86_64_CODE_4_GOTPCRELX,
        R_X86_64_CODE_4_GOTTPOFF,
        R_X86_64_CODE_4_GOTPC32_TLSDESC,
        R_X86_64_CODE_5_GOTPCRELX,
        R_X86_64_CODE_5_GOTTPOFF,
        R_X86_64_CODE_5_GOTPC32_TLSDESC,
        R_X86_64_CODE_6_GOTPCRELX,
        R_X86_64_CODE_6_GOTTPOFF,
        R_X86_64_CODE_6_GOTPC32_TLSDESC,
    ];
    let mut index = 0;
    while index < full.len() {
        set!(full[index], RC_FULL, RK_NONE);
        index += 1;
    }
    if pie && no_overflow {
        let class = classes[R_X86_64_32 as usize];
        classes[R_X86_64_32 as usize] =
            (class & !(RC_PIE_ABS | RK_MASK << RK_SHIFT)) | RC_ABS64 | (RK_ABSREF << RK_SHIFT);
        classes[R_X86_64_32S as usize] = RC_KNOWN | if symbols { RC_SYMBOL } else { 0 };
    }
    classes
}
pub type ClassTables = [[[[[[u8; 256]; 2]; 2]; 2]; 2]; 2];
pub static RCLASS: ClassTables = build_rclasses();
pub static X32_RCLASS: ClassTables = tables(true);
pub const fn build_rclasses() -> ClassTables {
    tables(false)
}
/// The classes of a link with these options, for an object with 64-bit pointers or an x32 one.
#[inline]
pub fn link_classes(x32: bool, [pie, shared, symbols, no_overflow, absolute]: [bool; 5]) -> &'static [u8; 256] {
    let tables = if x32 { &X32_RCLASS } else { &RCLASS };
    &tables[pie as usize][shared as usize][symbols as usize][no_overflow as usize][absolute as usize]
}
const fn tables(x32: bool) -> ClassTables {
    let mut tables = [[[[[[0u8; 256]; 2]; 2]; 2]; 2]; 2];
    let mut bits = 0;
    while bits < 32 {
        let [pie, shared, symbols, no_overflow, absolute] =
            [bits & 16 != 0, bits & 8 != 0, bits & 4 != 0, bits & 2 != 0, bits & 1 != 0];
        let mut classes = build_rclass(pie, shared, symbols, no_overflow, absolute);
        // An x32 pointer is a full dynamic word. Select the table once per
        // object so the relocation loop keeps its single class lookup.
        if x32 {
            classes[R_X86_64_32 as usize] = classes[R_X86_64_64 as usize];
        }
        tables[pie as usize][shared as usize][symbols as usize][no_overflow as usize][absolute as usize] = classes;
        bits += 1;
    }
    tables
}
