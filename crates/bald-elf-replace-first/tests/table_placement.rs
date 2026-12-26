use bald_elf_replace_elf::{SECTION_SIZE, SEGMENT_SIZE, Section, Segment};
use bald_elf_replace_first::{Edit, first};
use bald_elf_replace_image::Image;
use bald_elf_replace_room::Room;
use bald_elf_types::{PF_R, PT_LOAD, SHF_ALLOC, SHT_NOBITS, SHT_PROGBITS, SHT_STRTAB};

const BASE: u64 = 0x400000;
const FRAME: u64 = 160;
const TABLE: u64 = 208;

fn image_with_neighbor(neighbor: Section) -> Vec<u8> {
    let names = b"\0.eh_frame\0.eh_frame_hdr\0.shstrtab\0";
    let section = |name, offset| Section {
        name,
        offset,
        addr: BASE + offset,
        size: 8,
        kind: SHT_PROGBITS,
        flags: SHF_ALLOC,
        align: 8,
        ..Section::default()
    };
    let sections = [
        Section::default(),
        section(1, FRAME),
        section(11, TABLE),
        neighbor,
        Section { name: 25, kind: SHT_STRTAB, offset: 256, size: names.len() as u64, ..Section::default() },
    ];
    let shoff = 320;
    let mut bytes = vec![0; shoff + sections.len() * SECTION_SIZE];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    bytes[16..18].copy_from_slice(&2u16.to_le_bytes());
    bytes[18..20].copy_from_slice(&62u16.to_le_bytes());
    bytes[32..40].copy_from_slice(&64u64.to_le_bytes());
    bytes[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    bytes[52..54].copy_from_slice(&64u16.to_le_bytes());
    bytes[54..56].copy_from_slice(&(SEGMENT_SIZE as u16).to_le_bytes());
    bytes[56..58].copy_from_slice(&1u16.to_le_bytes());
    bytes[58..60].copy_from_slice(&(SECTION_SIZE as u16).to_le_bytes());
    bytes[60..62].copy_from_slice(&(sections.len() as u16).to_le_bytes());
    bytes[62..64].copy_from_slice(&4u16.to_le_bytes());
    let segment = Segment { kind: PT_LOAD, flags: PF_R, vaddr: BASE, filesz: 256, memsz: 256, align: 4096, offset: 0 };
    bytes[64..64 + SEGMENT_SIZE].copy_from_slice(&segment.encode());
    bytes[256..256 + names.len()].copy_from_slice(names);
    for (out, s) in bytes[shoff..].as_chunks_mut::<SECTION_SIZE>().0.iter_mut().zip(sections) {
        out.copy_from_slice(&s.encode());
    }
    bytes
}

#[test]
fn first_patch_relocates_both_unwind_tables_if_either_reservation_is_occupied() {
    let adjacent = Section {
        flags: SHF_ALLOC,
        kind: SHT_PROGBITS,
        offset: FRAME + 32,
        addr: BASE + FRAME + 32,
        size: 5,
        ..Section::default()
    };
    let neighbors = [
        (adjacent, true),
        (Section { size: 65536, ..Section::default() }, true),
        (Section { flags: 0, offset: FRAME + 16, ..adjacent }, false),
        (Section { flags: 0, offset: TABLE + 16, ..adjacent }, false),
        (Section { kind: SHT_NOBITS, addr: BASE + FRAME, size: 16, ..adjacent }, false),
        (Section { kind: SHT_NOBITS, addr: BASE + FRAME + 32, offset: FRAME + 1, ..adjacent }, true),
    ];
    for (neighbor, reuse) in neighbors {
        let bytes = image_with_neighbor(neighbor);
        let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let room = Room { unwind: Some(bald_elf_replace_room::Unwind { frame: 32, header: 32 }), ..Room::default() };
        let state = first(&image, [0; 16], bytes.len() as u64, room, Edit::default()).unwrap();
        for (area, offset) in [(state.eh_frame, FRAME), (state.eh_frame_hdr, TABLE)] {
            if reuse {
                assert_eq!((area.offset(), area.vaddr(), area.capacity()), (offset, BASE + offset, 32));
            } else {
                assert!(area.offset() >= bytes.len() as u64 && area.vaddr() >= BASE + 256);
            }
        }
    }
}

#[test]
fn moved_frame_reuses_the_terminator_for_the_next_append() {
    use bald_elf_replace_eh::{moved, parse};
    use bald_elf_replace_spans::cursor::Area;

    // zR CIE, one 16-bit PC-relative FDE, and the zero terminator.
    let mut bytes = [0; 40];
    bytes[..20].copy_from_slice(&[16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', 0, 1, 0x78, 16, 1, 0x1a, 0, 0, 0]);
    bytes[20] = 12;
    bytes[24] = 24;
    bytes[28..30].copy_from_slice(&512u16.to_le_bytes());
    bytes[30] = 8;
    let frames = parse(&bytes).unwrap();
    let area = Area::new(0x1100, 0, 0, 40).unwrap();
    let out = moved(&frames, 0x1000, area.vaddr()).unwrap();
    assert_eq!(&out[28..30], &256u16.to_le_bytes());
    let mut records = out;
    records.truncate(frames.end());
    let stored = area.finish_eh_frame(&mut records).unwrap();
    assert_eq!(&records[frames.end()..], &[0; 4]);
    assert_eq!(stored.used(), 36);
    assert_eq!(stored.cursor().next(), area.vaddr() + 36);
    assert_eq!(stored.cursor().end() - stored.cursor().next(), 4);
    assert_eq!(stored.finish_eh_frame(&mut vec![1]), None);
}

#[test]
fn first_declines_unrepresentable_file_and_address_reservations() {
    let bytes = image_with_neighbor(Section::default());
    let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    assert!(first(&image, [0; 16], u64::MAX, Room::default(), Edit::default()).is_none());
    let room = Room {
        protected: Some(bald_elf_replace_room::Protected { address: BASE + 16, capacity: u64::MAX }),
        ..Room::default()
    };
    assert!(first(&image, [0; 16], bytes.len() as u64, room, Edit::default()).is_none());
}
