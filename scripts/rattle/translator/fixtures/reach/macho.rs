//! Exercise the real Mach-O disk records, their derives and signed bitfields.
use bald_macho_types::{
    BuildVersionCommand, DyldInfoCommand, DylibCommand, DylinkerCommand, DysymtabCommand, EntryPointCommand,
    LinkeditDataCommand, LoadCommand, MachHeader, MachHeader64, Nlist, Nlist64, RelocationInfo, Section, Section64,
    SegmentCommand, SegmentCommand64, SymtabCommand, name16, to_name16, version_min_command,
};
use bytemuck::{Pod, bytes_of, pod_read_unaligned, try_from_bytes};

fn record<T: Pod>(size: usize) {
    assert_eq!(std::mem::size_of::<T>(), size);
    let value = T::zeroed();
    let bytes = bytes_of(&value);
    assert_eq!(bytes.len(), size);
    assert!(bytes.iter().all(|v| *v == 0));
    assert!(try_from_bytes::<T>(&bytes[1..]).is_err());
}

fn layouts() {
    record::<MachHeader>(28);
    record::<MachHeader64>(32);
    record::<LoadCommand>(8);
    record::<SegmentCommand>(56);
    record::<SegmentCommand64>(72);
    record::<Section>(68);
    record::<Section64>(80);
    record::<SymtabCommand>(24);
    record::<DysymtabCommand>(80);
    record::<EntryPointCommand>(24);
    record::<DylibCommand>(24);
    record::<DylinkerCommand>(12);
    record::<BuildVersionCommand>(24);
    record::<LinkeditDataCommand>(16);
    record::<DyldInfoCommand>(48);
    record::<Nlist>(12);
    record::<Nlist64>(16);
    record::<RelocationInfo>(8);
}

#[inline(never)]
pub fn decode_addend(r: &RelocationInfo) -> i64 {
    r.arm64_addend()
}

#[inline(never)]
pub fn decode_symbol(r: &RelocationInfo) -> u32 {
    r.symbolnum()
}

fn relocations() {
    let mut bytes = [0u8; 9];
    bytes[1..5].copy_from_slice(&(-17i32).to_le_bytes());
    let mut total = 0i64;
    for tags in 0..256u32 {
        for n in 0..256u32 {
            let symbol = match n {
                0 => 0,
                1 => 0x7f_ffff,
                2 => 0x80_0000,
                3 => 0xff_ffff,
                _ => n * 0x010101,
            };
            let info = (tags << 24) | symbol;
            bytes[5..].copy_from_slice(&info.to_le_bytes());
            let r = pod_read_unaligned::<RelocationInfo>(&bytes[1..]);
            assert_eq!(r, RelocationInfo { r_address: -17, r_info: info });
            assert_eq!(bytes_of(&r), &bytes[1..]);
            assert_eq!(decode_symbol(&r), symbol);
            let expected = if symbol < 0x80_0000 { i64::from(symbol) } else { i64::from(symbol) - 0x100_0000 };
            assert_eq!(decode_addend(&r), expected);
            total += decode_addend(&r);
            assert_eq!(r.pcrel(), tags % 2 != 0);
            assert_eq!(r.is_extern(), (tags / 8) % 2 != 0);
            assert_eq!(u32::from(r.r_type()), tags / 16);
            assert_eq!(r.field_width(), 1usize << ((tags / 2) % 4));
        }
    }
    println!("65536 relocations sum={}", total);
}

// Measure both the isolated reader and a loop that can inline it. Make
// the checksum arithmetic identical even when overflow checks differ.
#[inline(never)]
pub fn scan_calls(input: &[RelocationInfo]) -> i64 {
    let mut total = 0i64;
    for r in input {
        total = total.wrapping_add(decode_addend(r));
    }
    total
}

#[inline(never)]
pub fn scan_bulk(input: &[RelocationInfo]) -> i64 {
    let mut total = 0i64;
    for r in input {
        total = total.wrapping_add(r.arm64_addend());
    }
    total
}

fn time_reads(bulk: bool) {
    let mut input = Vec::with_capacity(262144);
    for i in 0..262144u32 {
        input.push(RelocationInfo { r_address: i as i32, r_info: i.wrapping_mul(2654435761) });
    }
    let mut total = 0i64;
    for i in 0..128usize {
        input[i].r_info ^= 0x800000;
        let records = std::hint::black_box(input.as_slice());
        total += if bulk { scan_bulk(records) } else { scan_calls(records) };
    }
    println!("33554432 signed reads sum={}", total);
}

fn main() {
    let count = std::env::args().count();
    if count > 1 {
        time_reads(count == 3);
        return;
    }
    layouts();
    relocations();
    let word = RelocationInfo { r_address: -1, r_info: 42 };
    assert_eq!(format!("{:?}", word), "RelocationInfo { r_address: -1, r_info: 42 }");
    assert!(word != RelocationInfo { r_address: 0, r_info: 42 });
    let mut malformed = [0u8; 16];
    malformed[0] = 255;
    assert!(name16(&malformed).is_none());
    assert_eq!(name16(&to_name16("123456789012345é")), Some("123456789012345"));
    assert_eq!(name16(&to_name16("12345678901234é")), Some("12345678901234é"));
    assert_eq!(name16(&to_name16("__TEXT\0ignore")), Some("__TEXT"));
    assert_eq!(version_min_command(7, 0x000c_0000, false), Some(0x25));
    assert_eq!(version_min_command(7, 0x000d_0000, false), None);
    println!("18 records, names, version cutoffs");
}
