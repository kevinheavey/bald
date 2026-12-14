//! Link the DWARF v5 records emitted by RAD's dwarf_tests.c and read the
//! resulting PE with gimli. Both DWARF formats use an AMD64 object.

use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff_types::IMAGE_REL_AMD64_SECREL;
use bald_test_support_pe::pe::P;
use gimli::{
    AttributeValue, DebugAbbrev, DebugInfo, DebugLine, DebugLineOffset, EndianSlice, Format, IncompleteLineProgram,
    LineInstruction as Op, LittleEndian, UnitOffset,
};

use super::coff::{CODE, DATA, Section, Symbol, X64, link_image, write};
use super::image::optional_header;

type Reader<'a> = EndianSlice<'a, LittleEndian>;

fn string(bytes: &[u8]) -> AttributeValue<Reader<'_>> {
    AttributeValue::String(EndianSlice::new(bytes, LittleEndian))
}

// Discardable DWARF sections use /offset names in the PE section table.
// Resolve them through the image's COFF string table, as RAD's reader does.
fn section<'a>(image: &'a [u8], name: &str) -> &'a [u8] {
    let coff = optional_header(image) - 20;
    let strings = Le::get_at::<u32>(image, coff + 8) as usize + 18 * Le::get_at::<u32>(image, coff + 12) as usize;
    let start = coff + 20 + usize::from(Le::get_at::<u16>(image, coff + 16));
    let count = usize::from(Le::get_at::<u16>(image, coff + 2));
    for header in image[start..start + count * 40].as_chunks::<40>().0 {
        if header[0] != b'/' {
            continue;
        }
        let offset: usize = std::str::from_utf8(&header[1..8]).unwrap().trim_end_matches('\0').parse().unwrap();
        let raw_name = &image[strings + offset..];
        if raw_name.split(|&b| b == 0).next() == Some(name.as_bytes()) {
            let at = Le::get_at::<u32>(header, 20) as usize;
            return &image[at..at + Le::get_at::<u32>(header, 8) as usize];
        }
    }
    panic!("missing {name}");
}

fn lines(data: &[u8]) -> IncompleteLineProgram<Reader<'_>> {
    DebugLine::new(data, LittleEndian).program(DebugLineOffset(0), 8, None, None).unwrap()
}

fn link_dwarf(format: Format, abbrev: &[u8], info: &[u8], line: &[u8]) -> Vec<u8> {
    let t = P::new();
    let offset = match format {
        Format::Dwarf32 => 8,
        Format::Dwarf64 => 16,
    };
    // Prepend an empty abbreviation table so even a single object requires
    // a nonzero SECREL fixup. The field is eight bytes wide in DWARF64.
    let abbrev = [&[0][..], abbrev].concat();
    let flags = DATA | bald_coff_types::IMAGE_SCN_MEM_DISCARDABLE;
    let input = write(
        &t,
        "dwarf.obj",
        X64,
        &[
            Section::new(".text", b"\x90\x90\x90\xc3", CODE),
            Section::new(".debug_abbrev", &abbrev, flags),
            Section::new(".debug_info", info, flags).with_relocations(&[(offset, 1, IMAGE_REL_AMD64_SECREL)]),
            Section::new(".debug_line", line, flags),
        ],
        &[Symbol::external("entry", 1, 0), Symbol::local(".debug_abbrev", 2, 1)],
    );
    let image = fs::read(link_image(&t, "a.exe", &["/debug:full"], &[&input])).unwrap();
    let mut expected = info.to_vec();
    expected[offset as usize] = 1;
    let linked_info = section(&image, ".debug_info");
    let linked_line = section(&image, ".debug_line");
    let linked_abbrev = section(&image, ".debug_abbrev");
    assert_eq!(linked_abbrev, abbrev);
    assert_eq!(linked_info, expected);
    assert_eq!(linked_line, line);

    let mut units = DebugInfo::new(linked_info, LittleEndian).units();
    let unit = units.next().unwrap().unwrap();
    assert!(units.next().unwrap().is_none());
    assert_eq!(unit.format(), format);
    assert_eq!(unit.length_including_self(), linked_info.len());
    assert_eq!(unit.debug_abbrev_offset().0, 1);
    let abbrevs = unit.abbreviations(&DebugAbbrev::new(linked_abbrev, LittleEndian)).unwrap();
    let mut entries = unit.entries(&abbrevs);
    let root = entries.next_dfs().unwrap().unwrap();
    assert_eq!(root.tag(), gimli::DW_TAG_compile_unit);
    assert_eq!(root.attr_value(gimli::DW_AT_producer), Some(string(b"RAD DWARF WRITER")));
    let program = lines(linked_line);
    let header = program.header();
    assert_eq!(header.encoding(), unit.encoding());
    assert_eq!((header.version(), header.address_size()), (5, 8));
    assert_eq!(header.unit_length() + usize::from(format.initial_length_size()), linked_line.len());
    image
}

const SIMPLE_ABBREV: &[u8] = &[1, 0x11, 0, 0x25, 8, 0, 0, 0];
const LINE_HEADER: &[u8] = &[1, 1, 1, 0xfb, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];
const EMPTY_FILES: &[u8] = &[1, 1, 8, 1, 0, 2, 1, 8, 2, 15, 0];
const END: &[u8] = &[0, 1, 1];

fn line32(files: &[u8], program: &[u8]) -> Vec<u8> {
    let header = (LINE_HEADER.len() + files.len()) as u32;
    let len = 8 + header + program.len() as u32;
    [&len.to_le_bytes()[..], &[5, 0, 8, 0], &header.to_le_bytes(), LINE_HEADER, files, program].concat()
}

#[test]
fn dwarf_32bit() {
    let info = b"\x1a\0\0\0\x05\0\x01\x08\0\0\0\0\x01RAD DWARF WRITER\0";
    link_dwarf(Format::Dwarf32, SIMPLE_ABBREV, info, &line32(EMPTY_FILES, END));
}

#[test]
fn dwarf_64bit() {
    let info = b"\xff\xff\xff\xff\x1e\0\0\0\0\0\0\0\x05\0\x01\x08\0\0\0\0\0\0\0\0\x01RAD DWARF WRITER\0";
    let line =
        [&b"\xff\xff\xff\xff\x2c\0\0\0\0\0\0\0\x05\0\x08\0\x1d\0\0\0\0\0\0\0"[..], LINE_HEADER, EMPTY_FILES, END]
            .concat();
    link_dwarf(Format::Dwarf64, SIMPLE_ABBREV, info, &line);
}

fn link_lines(files: &[u8], program: &[u8]) -> Vec<u8> {
    let abbrev = &[1, 0x11, 0, 0x25, 8, 0x1b, 8, 3, 8, 0x10, 0x17, 0, 0, 0];
    let info = b"\x2f\0\0\0\x05\0\x01\x08\0\0\0\0\x01RAD DWARF WRITER\0c:/devel/\0test.c\0\0\0\0\0";
    let image = link_dwarf(Format::Dwarf32, abbrev, info, &line32(files, program));
    section(&image, ".debug_line").to_vec()
}

#[test]
fn dwarf_line_opcodes() {
    let max = &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 1]; // ULEB128
    let source = b"int main() { return 057; }\n";
    let other = b"a quick brown fox jumps over the lazy dog\n";
    let files = [
        &b"\x01\x01\x08\x02c:/devel/\0d:/foobar\0"[..],
        // Path, directory, time, size, MD5 and LLVM source.
        &[6, 1, 8, 2, 15, 3, 15, 4, 15, 5, 30, 0x81, 0x40, 8, 2],
        b"test.c\0\0",
        max,
        &[0xba, 2],
        &[0xcc; 16],
        source,
        b"\0",
        b"qwe.c\0\x01\x7b",
        max,
        &[0xff; 16],
        other,
        b"\0",
    ]
    .concat();
    let opcodes = [
        &[1, 2, 7, 2, 0xf9][..],
        &max[1..],
        &[3, 4, 3, 0x7c, 4, 0, 5],
        max,
        &[5, 0, 6, 6, 7, 8, 9, 0xff, 0xff, 10, 11, 12],
        max,
        &[0, 9, 2],
        &0xdead_beef_cafe_babe_u64.to_le_bytes(),
        &[0, 2, 4, 2],
        END,
    ]
    .concat();
    let data = link_lines(&files, &opcodes);
    let program = lines(&data);
    let header = program.header();
    assert_eq!((header.line_base(), header.line_range(), header.opcode_base()), (-5, 14, 13));
    assert_eq!(header.include_directories(), &[string(b"c:/devel/"), string(b"d:/foobar")]);
    assert_eq!(header.file_names().len(), 2);
    for (i, (path, time, size, md5, text)) in
        [(&b"test.c"[..], u64::MAX, 314, 0xcc, &source[..]), (&b"qwe.c"[..], 123, u64::MAX, 0xff, &other[..])]
            .into_iter()
            .enumerate()
    {
        let file = &header.file_names()[i];
        assert_eq!(file.path_name(), string(path));
        assert_eq!(file.directory_index(), i as u64);
        assert_eq!((file.timestamp(), file.size()), (time, size));
        assert_eq!(file.md5(), &[md5; 16]);
        assert_eq!(file.source(), Some(string(text)));
    }
    // Inspect instructions directly: RAD deliberately wraps the address register.
    let mut instructions = header.instructions();
    for op in [
        Op::Copy,
        Op::AdvancePc(7),
        Op::AdvancePc(u64::MAX - 6),
        Op::AdvanceLine(4),
        Op::AdvanceLine(-4),
        Op::SetFile(0),
        Op::SetColumn(u64::MAX),
        Op::SetColumn(0),
        Op::NegateStatement,
        Op::NegateStatement,
        Op::SetBasicBlock,
        Op::ConstAddPc,
        Op::FixedAddPc(u16::MAX),
        Op::SetPrologueEnd,
        Op::SetEpilogueBegin,
        Op::SetIsa(u64::MAX),
        Op::SetAddress(0xdead_beef_cafe_babe),
        Op::SetDiscriminator(2),
        Op::EndSequence,
    ] {
        assert_eq!(instructions.next_instruction(header).unwrap(), Some(op));
    }
    assert_eq!(instructions.next_instruction(header).unwrap(), None);
}

#[test]
fn dwarf_line_emit() {
    let files = b"\x01\x01\x08\x01c:/devel/\0\x02\x01\x08\x02\x0f\x01test.c\0\0";
    // Start at (1000, 10000). For deltas outside [-5, 8], RAD uses
    // advance_pc, advance_line and copy instead of a single special opcode.
    let mut ops = vec![4, 0, 2, 0xe8, 7, 3, 0x8f, 0xce, 0, 1];
    for i in 0..=5 {
        ops.extend([0x20 - i, 3, i]);
    }
    ops.extend([2, 1, 3, 0x7a, 1, 3, 6]);
    for i in 0..=8 {
        ops.extend([0x20 + i, 3, (128 - i) & 127]);
    }
    ops.extend([2, 1, 3, 9, 1, 3, 0x77]);
    ops.extend(END);
    // New sequence, including a zero-delta row.
    ops.extend([4, 0, 2, 1, 3, 0xe7, 7, 1]);
    for i in 0..9 {
        for k in 0..(255 - 13 - i) / 14 {
            ops.push(18 + i + k * 14);
        }
    }
    ops.extend(END);

    let data = link_lines(files, &ops);
    let mut rows = lines(&data).rows();
    let mut check = |address, line, end| {
        let (_, row) = rows.next_row().unwrap().unwrap();
        assert_eq!(row.file_index(), 0);
        assert_eq!((row.address(), row.line().unwrap().get(), row.end_sequence()), (address, line, end));
    };
    check(1000, 10000, false);
    for i in 0..=6 {
        check(1001 + i, 10000 - i, false);
    }
    for i in 0..=9 {
        check(1008 + i, 10000 + i, false);
    }
    check(1017, 10000, true);
    let (mut address, mut line) = (1, 1000);
    check(address, line, false);
    for i in 0..9 {
        for k in 0..(242 - i) / 14 {
            address += k;
            line += i;
            check(address, line, false);
        }
    }
    check(1161, 1586, true);
    assert!(rows.next_row().unwrap().is_none());
}

#[test]
fn dwarf_writer() {
    // RAD's seven abbreviations. The two members use different forms:
    // m1 has an implicit byte size of 123 in the abbreviation itself.
    let abbrev = &[
        1, 0x11, 1, 0x25, 8, 0x13, 11, 0x53, 12, 0x11, 1, 0x12, 1, 0, 0, // compile unit
        2, 0x24, 0, 11, 11, 0x3e, 11, 3, 8, 0, 0, // base type
        3, 0x26, 0, 0x49, 0x11, 0, 0, // const type
        4, 0x13, 1, 3, 8, 11, 15, 0, 0, // structure
        5, 13, 0, 3, 8, 0x49, 0x11, 0x38, 11, 0, 0, // m0
        6, 13, 0, 3, 8, 0x49, 0x11, 0x38, 11, 11, 0x21, 0xfb, 0, 0, 0, // m1
        7, 0x2e, 0, 0x3f, 12, 0x27, 12, 0x11, 1, 0x12, 1, 3, 8, 0x49, 0x11, 0x40, 0x18, 0, 0, // subprogram
        0,
    ];
    let range = &b"\0\x10\0\x40\x01\0\0\0\x04\x10\0\x40\x01\0\0\0"[..];
    let info = [
        &b"\x70\0\0\0\x05\0\x01\x08\0\0\0\0\x01RAD DWARF WRITER\0\x0c\x01"[..],
        range,
        b"\x02\x01\x06char\0\x03\x30\x02\x01\x06char\0",
        b"\x04FooBar\0\x5a\x05m0\0\x30\0\x06m1\0\x30\x0a\0",
        b"\x07\x01\x01",
        range,
        b"main\0\x42\x01\x57\0",
    ]
    .concat();
    let image = link_dwarf(Format::Dwarf32, abbrev, &info, &line32(EMPTY_FILES, END));
    let unit = DebugInfo::new(section(&image, ".debug_info"), LittleEndian).units().next().unwrap().unwrap();
    let abbrevs = unit.abbreviations(&DebugAbbrev::new(section(&image, ".debug_abbrev"), LittleEndian)).unwrap();
    let mut entries = unit.entries(&abbrevs);
    for (depth, tag, name, ty) in [
        (0, gimli::DW_TAG_compile_unit, None, None),
        (1, gimli::DW_TAG_base_type, Some("char"), None),
        (1, gimli::DW_TAG_const_type, None, Some(0x30)),
        (1, gimli::DW_TAG_base_type, Some("char"), None),
        (1, gimli::DW_TAG_structure_type, Some("FooBar"), None),
        (2, gimli::DW_TAG_member, Some("m0"), Some(0x30)),
        (2, gimli::DW_TAG_member, Some("m1"), Some(0x30)),
        (1, gimli::DW_TAG_subprogram, Some("main"), Some(0x42)),
    ] {
        let die = entries.next_dfs().unwrap().unwrap();
        assert_eq!((die.depth(), die.tag()), (depth, tag));
        assert_eq!(die.attr_value(gimli::DW_AT_name), name.map(|s| string(s.as_bytes())));
        assert_eq!(die.attr_value(gimli::DW_AT_type), ty.map(|off| AttributeValue::UnitRef(UnitOffset(off))));
        if name == Some("m1") {
            assert_eq!(die.attr_value(gimli::DW_AT_byte_size).unwrap().udata_value(), Some(123));
        }
    }
    assert!(entries.next_dfs().unwrap().is_none());
}
