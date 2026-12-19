// Reopen a fixed ELF64LE layout. The program header count, the two
// dynamic rows and the null terminator are fixed. Read the records,
// recover both tag destinations, map the table and application words,
// then check the signed implicit addends after literal and bitmap visits.
use super::{DT_RELR, DT_RELRSZ, Dynamic, Tags, decode, span};
use bald_elf_replace_elf::{Dyn, Elf, Segment, u64_at};
use bald_elf_types::{PT_DYNAMIC, PT_LOAD};

#[kani::proof]
#[kani::unwind(4)]
fn reopening_a_published_table_recovers_the_mapped_addend() {
    let (base, left, right): (u64, i64, i64) = kani::any();
    // A bitmap advances 63 slots even with only the low bit set.
    kani::assume(base & 1 == 0 && base <= u64::MAX - 528);
    let mut data = [0; 256];
    data[..6].copy_from_slice(b"\x7fELF\x02\x01");
    data[16] = 3;
    data[18] = 62;
    data[32] = 64;
    data[52] = 64;
    data[54] = 56;
    data[56] = 2;
    let load = Segment { kind: PT_LOAD, offset: 224, vaddr: base, filesz: 32, memsz: 32, ..Segment::default() };
    let tags = Segment { kind: PT_DYNAMIC, offset: 176, filesz: 48, memsz: 48, ..Segment::default() };
    data[64..120].copy_from_slice(&load.encode());
    data[120..176].copy_from_slice(&tags.encode());
    data[176..184].copy_from_slice(&(DT_RELR as u64).to_le_bytes());
    data[184..192].copy_from_slice(&base.to_le_bytes());
    data[192..200].copy_from_slice(&(DT_RELRSZ as u64).to_le_bytes());
    data[200..208].copy_from_slice(&16u64.to_le_bytes());
    data[224..232].copy_from_slice(&(base + 16).to_le_bytes());
    data[232..240].copy_from_slice(&3u64.to_le_bytes());
    data[240..248].copy_from_slice(&left.to_le_bytes());
    data[248..256].copy_from_slice(&right.to_le_bytes());

    let elf = Elf::observed_pair(&data).unwrap();
    let at = elf.segments[1].offset;
    let row = |p: u64| {
        (p, Dyn { tag: u64_at(elf.data, p as usize).unwrap(), value: u64_at(elf.data, p as usize + 8).unwrap() })
    };
    let dynamic = Dynamic { entries: vec![row(at), row(at + 16)] };
    assert!(row(at + 32).1.tag == 0);
    let (tags, address, size) = Tags::read(&dynamic).unwrap();
    assert!(tags.address == 176 && tags.size == 192);
    // Establish exact offsets before indexing, to keep each slice
    // concrete instead of representing the entire file at every load.
    assert!(address == base && size == 16 && elf.offset_of(address) == Some(224));
    let sites = decode(span(elf.data, 224, 16).unwrap()).unwrap();
    assert!(sites.len() == 2 && sites[0] == base + 16 && sites[1] == base + 24);
    assert!(elf.offset_of(sites[0]) == Some(240) && elf.offset_of(sites[1]) == Some(248));
    let addend = |offset| {
        let bytes = span(elf.data, offset, 8).unwrap();
        i64::from_le_bytes(bytes.try_into().unwrap())
    };
    assert!(addend(240) == left && addend(248) == right);
    kani::cover!(base > 1 << 32 && left == i64::MIN, "high address and most negative addend");
    kani::cover!(base % 8 == 2 && right == -1, "unaligned signed addend");
    kani::cover!(base == 0 && left == 0, "address zero and null addend");
    kani::cover!(base == u64::MAX - 529 && right == i64::MAX, "highest even base");
}
