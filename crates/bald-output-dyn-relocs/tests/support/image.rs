//! A parseable ELF64 image with disjoint virtual and file addresses.
//! Two different destinations leave stale but readable tables behind.
use bald_elf_replace_elf::{Rela, Segment, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_relr::rewrite;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELR, DT_RELRENT, DT_RELRSZ, PF_R, PF_W, PT_DYNAMIC, PT_LOAD, R_X86_64_RELATIVE};
use bald_par::Par;

pub const METADATA: u64 = 1 << 32;
pub const FIRST: usize = 0x1000;
pub const SECOND: usize = 0x2000;
pub const PAYLOAD: usize = 0x3000;
pub const BASE: u64 = 0x4000;
pub const SIZE: usize = 0x2000;
pub const DYNAMIC: usize = 256;

pub fn fixture(table: &[u8]) -> Vec<u8> {
    assert!(table.len() <= SECOND - FIRST);
    let mut file = vec![0; PAYLOAD + SIZE];
    file[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    file[16] = 3;
    file[18] = 62;
    file[20] = 1;
    file[32] = 64;
    file[52] = 64;
    file[54] = 56;
    file[56] = 3;
    let segment = |kind, offset, vaddr, size, align| Segment {
        kind,
        flags: PF_R | PF_W,
        offset,
        vaddr,
        filesz: size,
        memsz: size,
        align,
    };
    let data = segment(PT_LOAD, PAYLOAD as u64, BASE, SIZE as u64, 4096);
    let tables = segment(PT_LOAD, 0, METADATA, PAYLOAD as u64, 4096);
    let dynamic = segment(PT_DYNAMIC, DYNAMIC as u64, METADATA + DYNAMIC as u64, 64, 8);
    file[64..120].copy_from_slice(&data.encode());
    file[120..176].copy_from_slice(&tables.encode());
    file[176..232].copy_from_slice(&dynamic.encode());
    for (i, (tag, value)) in
        [(DT_RELR, METADATA + FIRST as u64), (DT_RELRSZ, table.len() as u64), (DT_RELRENT, 8)].into_iter().enumerate()
    {
        let at = DYNAMIC + 16 * i;
        file[at..at + 8].copy_from_slice(&tag.to_le_bytes());
        file[at + 8..at + 16].copy_from_slice(&value.to_le_bytes());
    }
    file[FIRST..].fill(0xa5);
    file[FIRST..FIRST + table.len()].copy_from_slice(table);
    file
}

pub fn destination(at: usize, capacity: usize) -> Area {
    assert!(matches!(at, FIRST | SECOND) && capacity <= SECOND - FIRST);
    Area::new(METADATA + at as u64, at as u64, 0, capacity as u64).unwrap()
}

// Resolve the published extent from the bytes, independently of Image.
pub fn table(file: &[u8]) -> &[u8] {
    let word = |at| u64::from_le_bytes(file[at..at + 8].try_into().unwrap());
    assert_eq!(word(DYNAMIC + 40), 8);
    let start = (word(DYNAMIC + 8) - METADATA) as usize;
    let size = word(DYNAMIC + 24) as usize;
    &file[start..start + size]
}

pub type Patch = (Vec<u8>, Vec<(u64, u64)>);

/// One transaction for the differential oracle. Observe the ordered list
/// of field writes separately from the final table and its dynamic tags.
#[allow(clippy::disallowed_methods, reason = "test entry point for the production write queue")]
pub fn patch(data: &[u8], gone: impl Fn(u64) -> bool, records: &[Rela], capacity: usize) -> Result<Patch, String> {
    let mut file = fixture(data);
    let mut state = State { relr: destination(SECOND, capacity), ..State::default() };
    let mut writes = Writes::default();
    let image = Image::parse(&file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    rewrite(&image, &mut state, &gone, records, R_X86_64_RELATIVE, true, &mut writes)?;
    drop(image);
    let fields = writes
        .bytes
        .iter()
        .filter(|(at, _)| *at >= PAYLOAD as u64)
        .map(|(at, bytes)| (BASE + *at - PAYLOAD as u64, u64::from_le_bytes(bytes.as_slice().try_into().unwrap())))
        .collect();
    Par::enter(|par| writes.store_in(par, &mut file)).unwrap();
    Ok((table(&file).to_vec(), fields))
}

pub fn absent(records: &[Rela]) -> Result<(), String> {
    let mut file = fixture(&[]);
    file[DYNAMIC..DYNAMIC + 64].fill(0);
    let image = Image::parse(&file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let mut state = State { relr: destination(SECOND, 4096), ..State::default() };
    let mut writes = Writes::default();
    let result = rewrite(&image, &mut state, &|_| false, records, R_X86_64_RELATIVE, true, &mut writes);
    assert!(writes.bytes.is_empty());
    assert_eq!(state.relr, destination(SECOND, 4096));
    let (rest, extent) = result?;
    assert_eq!(rest, records);
    assert_eq!(extent, None);
    Ok(())
}
