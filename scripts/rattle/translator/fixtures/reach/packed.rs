//! Use the actual ELF record family on unaligned input and output.
use bald_elf_abi::{
    Dyn, Dyn32, Ehdr, Ehdr32, Phdr, Phdr32, Rel32, Rela, Rela32, Shdr, Shdr32, Sym, Sym32, put_reloc32,
};
use bytemuck::{Zeroable, bytes_of, from_bytes_mut};

#[inline(never)]
pub fn load_value(s: &Sym) -> u64 {
    s.st_value
}

#[inline(never)]
pub fn store_value(s: &mut Sym, value: u64) {
    s.st_value = value;
}

#[inline(never)]
pub fn load_name(s: &Sym) -> u32 {
    s.st_name
}

#[inline(never)]
pub fn load_section(s: &Sym) -> u16 {
    s.st_shndx
}

fn symbols() {
    let mut sum = 0u64;
    for n in 0..65536u32 {
        let mut storage = [0x55u8; 33];
        let start = (n as usize & 7) + 1;
        let name = n.wrapping_mul(0x173b1849);
        let value = u64::from(name).wrapping_mul(0x7fcaf001baabb001);
        let section = (n as u16).rotate_left(4);
        let s: &mut Sym = from_bytes_mut(&mut storage[start..start + 24]);
        s.st_shndx = section;
        s.st_name = name;
        store_value(s, value);
        let read = load_value(s);
        assert_eq!(read, value);
        assert_eq!(load_section(s), section);
        assert_eq!(load_name(s), name);
        assert_eq!(s.is_undef(), section == 0);
        assert_eq!(s.is_abs(), section == 0xfff1);
        assert_eq!(s.is_common(), section == 0xfff2);
        assert_eq!(s.sym_type(), 5);
        assert_eq!(s.binding(), 5);
        let mut expected = [0x55u8; 33];
        expected[start..start + 4].copy_from_slice(&name.to_le_bytes());
        expected[start + 6..start + 8].copy_from_slice(&section.to_le_bytes());
        expected[start + 8..start + 16].copy_from_slice(&value.to_le_bytes());
        assert_eq!(storage, expected);
        sum = sum.wrapping_add(read);
    }
    println!("symbols {sum}");
    let mut tls = Sym { st_name: 9, st_value: u64::MAX, st_size: 4, st_info: 0x16, st_other: 1, st_shndx: 0xf089 };
    let narrow = Sym32::try_from(&tls).unwrap();
    assert_eq!(bytes_of(&narrow), &[9, 0, 0, 0, 255, 255, 255, 255, 4, 0, 0, 0, 0x16, 1, 0x89, 0xf0]);
    tls.st_info = 0x12;
    assert!(Sym32::try_from(&tls).is_err());
}

fn headers() {
    let mut h = Ehdr::zeroed();
    h.e_ident[4] = 2;
    h.e_machine = 62;
    h.e_entry = 0x12345678;
    h.e_phnum = 1;
    h.e_shentsize = 64;
    let slim = Ehdr32::try_from(&h).unwrap();
    let b = bytes_of(&slim);
    assert_eq!(b.len(), 52);
    assert_eq!(b[4], 1);
    assert_eq!(b[18], 62);
    assert_eq!(&b[24..28], &[0x78, 0x56, 0x34, 0x12]);
    assert_eq!(&b[40..48], &[52, 0, 32, 0, 1, 0, 40, 0]);
    h.e_phoff = 1u64 << 32;
    assert!(Ehdr32::try_from(&h).is_err());
    let mut s = Shdr::zeroed();
    s.sh_size = 0x06050403;
    let section = Shdr32::try_from(&s).unwrap();
    assert_eq!(&bytes_of(&section)[20..24], &[3, 4, 5, 6]);
    s.sh_size = u64::MAX;
    assert!(Shdr32::try_from(&s).is_err());
    let mut p = Phdr::zeroed();
    p.p_flags = 5;
    let ph = Phdr32::try_from(&p).unwrap();
    assert_eq!(&bytes_of(&ph)[24..28], &[5, 0, 0, 0]);
    p.p_align = 1u64 << 32;
    assert!(Phdr32::try_from(&p).is_err());
    let mut d = Dyn::zeroed();
    d.d_tag = -2;
    d.d_val = 12;
    let entry = Dyn32::try_from(&d).unwrap();
    assert_eq!(bytes_of(&entry), &[254, 255, 255, 255, 12, 0, 0, 0]);
    d.d_tag = i64::MIN;
    assert!(Dyn32::try_from(&d).is_err());
}

fn relocations() {
    let r_info = (0xff_ffffu64 << 32) | 7;
    let mut r = Rela { r_info, r_offset: 0x12345678, r_addend: -2 };
    let mut out = [0xccu8; 14];
    assert_eq!(put_reloc32(&mut out[1..], &r, false).unwrap(), 8);
    assert_eq!(out, [0xcc, 0x78, 0x56, 0x34, 0x12, 7, 255, 255, 255, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc]);
    assert_eq!(put_reloc32(&mut out[1..], &r, true).unwrap(), 12);
    assert_eq!(out, [0xcc, 0x78, 0x56, 0x34, 0x12, 7, 255, 255, 255, 254, 255, 255, 255, 0xcc]);
    let saved = out;
    r.r_addend = 1i64 << 32;
    assert!(put_reloc32(&mut out[1..], &r, true).is_err());
    assert_eq!(out, saved);
    assert!(Rel32::try_from(&r).is_ok());
    r.r_addend = i64::from(i32::MIN);
    assert!(Rela32::try_from(&r).is_ok());
    r.r_addend = i64::from(i32::MIN) - 1;
    assert!(Rela32::try_from(&r).is_err());
    r.r_addend = i64::from(u32::MAX);
    assert!(Rela32::try_from(&r).is_ok());
    r.r_info = 0x100;
    assert!(Rel32::try_from(&r).is_err());
    r.r_info = 1u64 << 56;
    assert!(Rel32::try_from(&r).is_err());
    println!("headers and relocations matched");
}

fn main() {
    symbols();
    headers();
    relocations();
}
