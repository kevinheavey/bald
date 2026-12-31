//! Exercise the original COFF header derives and real relocation decoder.
use bald_binary_read::endian::{ByteOrder, Order};
use bald_coff_types::{
    FileHeader, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_MEM_EXECUTE, ObjectHeader, RelocationTable,
    RelocationTableError, SectionHeader,
};
use bytemuck::Zeroable;

#[inline(always)]
fn word<const B: bool>(b: &[u8; 4]) -> u32 {
    Order::<B>::get32(b)
}

#[inline(never)]
pub fn little_word(b: &[u8; 4]) -> u32 {
    word::<false>(b)
}
#[inline(never)]
pub fn big_word(b: &[u8; 4]) -> u32 {
    word::<true>(b)
}

fn write<const B: bool>(b: &mut [u8; 4], value: u32) {
    Order::<B>::put32(b, value);
}

fn check_orders() {
    let mut bytes = [0; 4];
    let mut acc = 0u32;
    for i in 0..65536u32 {
        let value = i.wrapping_mul(0x4bb17125);
        write::<true>(&mut bytes, value);
        assert_eq!(bytes, value.to_be_bytes());
        let be = big_word(&bytes);
        let le = little_word(&bytes);
        assert_eq!(be, value);
        assert_eq!(le, value.swap_bytes());
        write::<false>(&mut bytes, value);
        assert_eq!(bytes, value.to_le_bytes());
        assert_eq!(little_word(&bytes), value);
        assert_eq!(big_word(&bytes), le);
        acc = acc.wrapping_add(le ^ be);
    }
    println!("orders {}", acc);
}

fn check_headers() {
    assert_eq!(core::mem::size_of::<FileHeader>(), 20);
    assert_eq!(core::mem::size_of::<SectionHeader>(), 40);
    let mut file = FileHeader::zeroed();
    let bytes = bytemuck::bytes_of_mut(&mut file);
    bytes[0] = 0x64;
    bytes[1] = 0x86;
    bytes[2] = 9;
    bytes[16] = 0xf0;
    let object = ObjectHeader::from(file);
    assert_eq!(object.machine, 0x8664);
    assert_eq!(object.number_of_sections, 9);
    assert_eq!(object.size_of_optional_header, 240);
    assert_eq!(object.number_of_symbols, 0);
    let mut sections = [SectionHeader::zeroed(); 2];
    let payload = bytemuck::cast_slice_mut::<SectionHeader, u8>(&mut sections);
    assert_eq!(payload.len(), 80);
    payload[40..48].copy_from_slice(b".bss$123");
    payload[48] = 75;
    payload[56] = 32;
    let s = &mut sections[1];
    s.characteristics = IMAGE_SCN_CNT_UNINITIALIZED_DATA | IMAGE_SCN_MEM_EXECUTE | 0x0030_0000;
    assert_eq!(s.contribution_size(), 75);
    assert_eq!(s.contribution_alignment(false), 4);
    assert_eq!(s.contribution_alignment(true), 16);
    assert_eq!(sections[0].contribution_size(), 0);
    assert_eq!(bytemuck::cast_slice::<SectionHeader, u32>(&sections)[12], 75);
    let mut storage = [0u32; 11];
    let unaligned = &mut bytemuck::cast_slice_mut::<u32, u8>(&mut storage)[1..41];
    unaligned.copy_from_slice(bytemuck::bytes_of(&sections[1]));
    assert!(bytemuck::try_from_bytes::<SectionHeader>(unaligned).is_err());
    assert!(bytemuck::try_from_bytes::<SectionHeader>(&unaligned[..39]).is_err());
    let copied = bytemuck::pod_read_unaligned::<SectionHeader>(unaligned);
    assert_eq!(copied.name, *b".bss$123");
    assert_eq!(copied.contribution_size(), 75);
    println!("{} {} {}", object.machine, object.number_of_sections, copied.contribution_size());
}

fn check_relocations() {
    let mut section = SectionHeader::zeroed();
    assert_eq!(RelocationTable::parse(&[], &section).unwrap().iter().len(), 0);
    section.number_of_relocations = 2;
    let records = [0u8, 28, 0, 0, 0, 3, 0, 0, 0, 4, 0, 39, 0, 0, 0, 0xfe, 0xff, 0xff, 0xff, 6, 0];
    assert!(matches!(RelocationTable::parse(&records, &section), Err(RelocationTableError::MissingPointer)));
    section.pointer_to_relocations = 1;
    assert!(matches!(RelocationTable::parse(&records[..20], &section), Err(RelocationTableError::OutOfBounds)));
    let mut decoded = RelocationTable::parse(&records, &section).unwrap().iter();
    assert_eq!(decoded.len(), 2);
    let a = decoded.next().unwrap();
    let b = decoded.next().unwrap();
    assert!(decoded.next().is_none());
    assert_eq!(a.virtual_address, 28);
    assert_eq!(a.symbol.get(), 3);
    assert_eq!(a.rtype, 4);
    assert_eq!(b.virtual_address, 39);
    assert_eq!(b.symbol.get(), 0xffff_fffe);
    assert_eq!(b.rtype, 6);
    println!("{} {} {}", b.virtual_address, b.symbol.get(), b.rtype);
    section.characteristics = 0x0100_0000;
    assert!(matches!(
        RelocationTable::parse(&records, &section),
        Err(RelocationTableError::InvalidExtendedSentinel(2))
    ));
    section.number_of_relocations = u16::MAX;
    assert!(matches!(
        RelocationTable::parse(&records[..10], &section),
        Err(RelocationTableError::TruncatedExtendedCount)
    ));
    assert!(matches!(RelocationTable::parse(&records, &section), Err(RelocationTableError::ExtendedCountTooSmall(28))));
    let mut extended = vec![0u8; 1 + 65536 * 10];
    extended[3] = 1;
    extended[11..31].copy_from_slice(&records[1..]);
    let mut entries = RelocationTable::parse(&extended, &section).unwrap().iter();
    assert_eq!(entries.len(), 65535);
    assert_eq!(entries.next().unwrap().virtual_address, 28);
    assert_eq!(entries.next().unwrap().symbol.get(), 0xffff_fffe);
    assert_eq!(entries.count(), 65533);
    println!("extended {}", extended.len());
}

fn main() {
    check_orders();
    check_headers();
    check_relocations();
}
