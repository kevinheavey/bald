//! Which images the table writer takes.
use bald_elf_replace_elf::Writes;
use bald_elf_replace_elf::{Segment, TlsCalls};
use bald_elf_replace_image::Image;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{
    DT_RELA, DT_RELACOUNT, DT_RELAENT, DT_RELASZ, DT_RELR, DT_RELRENT, DT_RELRSZ, PT_DYNAMIC, PT_LOAD,
};
use bald_par::Par;

const BASE: u64 = 1 << 32;
const RELA: usize = 384;
const RELR: usize = 512;

fn empty(machine: u16) -> ([u8; 640], State) {
    let mut bytes = [0; 640];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    bytes[16] = 3;
    bytes[18..20].copy_from_slice(&machine.to_le_bytes());
    bytes[20] = 1;
    bytes[32] = 64;
    bytes[52] = 64;
    bytes[54] = 56;
    bytes[56] = 2;
    let segment = |kind, offset, size| Segment {
        kind,
        flags: 6,
        offset,
        vaddr: BASE + offset,
        filesz: size,
        memsz: size,
        align: 8,
    };
    bytes[64..120].copy_from_slice(&segment(PT_LOAD, 0, 640).encode());
    bytes[120..176].copy_from_slice(&segment(PT_DYNAMIC, 192, 128).encode());
    let tags = [
        (DT_RELA, BASE + RELA as u64),
        (DT_RELASZ, 0),
        (DT_RELAENT, 24),
        (DT_RELACOUNT, 0),
        (DT_RELR, BASE + RELR as u64),
        (DT_RELRSZ, 0),
        (DT_RELRENT, 8),
    ];
    for (row, (tag, value)) in bytes[192..].as_chunks_mut::<16>().0.iter_mut().zip(tags) {
        row[..8].copy_from_slice(&tag.to_le_bytes());
        row[8..].copy_from_slice(&value.to_le_bytes());
    }
    bytes[RELA..].fill(0x5a);
    let table = |offset, room| Area::new(BASE + offset, offset, 0, room).unwrap();
    let state = State { rela_dyn: table(RELA as u64, 96), relr: table(RELR as u64, 32), ..State::default() };
    (bytes, state)
}

#[test]
fn image_rejects_short_and_unsupported_dynamic_entries() {
    let (mut file, _) = empty(62);
    for tag in [0x6000000fu64, 0x60000011] {
        file[224..232].copy_from_slice(&tag.to_le_bytes());
        assert_eq!(
            Image::parse(&file, TlsCalls::Relax).err().as_deref(),
            Some("packed dynamic relocations are not re-placed")
        );
    }
    file[208..216].fill(0);
    assert!(Image::parse(&file, TlsCalls::Relax).is_ok());

    // A complete tag and no value. The zero tag only stops the scan
    // after the value is read. A short trailing chunk is ignored.
    file[632..].fill(0);
    file[152..160].copy_from_slice(&16u64.to_le_bytes());
    for offset in [641u64, 632] {
        file[128..136].copy_from_slice(&offset.to_le_bytes());
        assert_eq!(Image::parse(&file, TlsCalls::Relax).err().as_deref(), Some("the dynamic section is malformed"));
    }
    file[152..160].copy_from_slice(&8u64.to_le_bytes());
    assert!(Image::parse(&file, TlsCalls::Relax).is_ok());
}

#[test]
fn image_rejects_truncated_program_and_section_headers() {
    let (mut file, _) = empty(62);
    for len in [0, 6, 63] {
        assert!(Image::parse(&file[..len], TlsCalls::Relax).is_err());
    }
    for offset in [529, u64::MAX] {
        file[32..40].copy_from_slice(&offset.to_le_bytes());
        assert!(Image::parse(&file, TlsCalls::Relax).is_err());
    }
    file[32..40].copy_from_slice(&64u64.to_le_bytes());
    file[40..48].copy_from_slice(&620u64.to_le_bytes());
    file[60] = 1;
    assert!(Image::parse(&file, TlsCalls::Relax).is_err());
}

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for dynamic symbol admission")]
fn missing_dynsym_skips_rebuilding_but_bad_rows_do_not() {
    Par::enter(|par| {
        let (file, state) = empty(62);
        let check = |bytes: &[u8]| {
            let image = Image::parse(bytes, TlsCalls::Relax).unwrap();
            let exports = bald_elf_replace_dynsym::Exports {
                retired: Default::default(),
                defined: &[],
                added: None,
                unused: &Default::default(),
                unexported: &[],
                lld: false,
                numbered: &[],
            };
            let mut writes = Writes::default();
            let out =
                bald_elf_replace_dynsym::rewrite(par, &image, &mut state.clone(), &exports, (&[], &[]), &mut writes);
            assert!(writes.bytes.is_empty());
            out.map(|rebuilt| rebuilt.is_some())
        };
        assert_eq!(check(&file), Ok(false));
        // Three section headers at 640. Index 1 is a single undefined
        // symbol at 320, linked to the string section at index 2.
        let mut valid = [0u8; 832];
        valid[..640].copy_from_slice(&file);
        valid[40..48].copy_from_slice(&640u64.to_le_bytes());
        valid[58] = 64;
        valid[60] = 3;
        valid[345] = b'a';
        valid[704 + 4] = 11;
        valid[704 + 24..704 + 32].copy_from_slice(&320u64.to_le_bytes());
        valid[704 + 32] = 24;
        valid[704 + 40] = 2;
        valid[768 + 4] = 3;
        valid[768 + 24..768 + 32].copy_from_slice(&344u64.to_le_bytes());
        valid[768 + 32] = 3;
        assert_eq!(check(&valid), Ok(false));
        let mut file = valid;
        file[704 + 24..704 + 32].copy_from_slice(&832u64.to_le_bytes());
        assert_eq!(check(&file), Err("the image's .dynsym is malformed".into()));
        let mut file = valid;
        file[704 + 40] = 99;
        assert_eq!(check(&file), Err("the image's .dynstr is malformed".into()));
        let mut file = valid;
        file[326..328].copy_from_slice(&u16::MAX.to_le_bytes());
        assert_eq!(check(&file), Err("the image's .dynsym is malformed".into()));
        let mut file = valid;
        file[320] = 3;
        assert_eq!(check(&file), Err("an imported name is malformed".into()));
    });
}
