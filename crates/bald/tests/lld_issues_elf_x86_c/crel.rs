use super::*;

fn uleb(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 127) as u8;
        value >>= 7;
        out.push(byte | if value == 0 { 0 } else { 128 });
        if value == 0 {
            break;
        }
    }
}

fn sleb(mut value: i64, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 127) as u8;
        value >>= 7;
        let done = (value == 0 && byte & 64 == 0) || (value == -1 && byte & 64 != 0);
        out.push(byte | if done { 0 } else { 128 });
        if done {
            break;
        }
    }
}

/// Re-encode every SHT_RELA section of `path` as SHT_CREL, as
/// `-Wa,--crel` would have written it (the host assembler may be too old).
fn compact_relocations(path: &Path) {
    let mut bytes = std::fs::read(path).unwrap();
    let shoff = u64_at(&bytes, 0x28) as usize;
    let shnum = u16_at(&bytes, 0x3c) as usize;
    for index in 0..shnum {
        let header = shoff + index * 64;
        if u32_at(&bytes, header + 4) != 4 {
            continue;
        }
        let begin = u64_at(&bytes, header + 24) as usize;
        let len = u64_at(&bytes, header + 32) as usize;
        let mut encoded = Vec::new();
        uleb(((len / 24) as u64) * 8 + 4, &mut encoded);
        let (mut offset, mut symbol, mut kind, mut addend) = (0u64, 0i64, 0i64, 0i64);
        for record in bytes[begin..begin + len].as_chunks::<24>().0 {
            let next_offset = u64_at(record, 0);
            let info = u64_at(record, 8);
            let next_symbol = (info >> 32) as i64;
            let next_kind = (info as u32) as i64;
            let next_addend = u64_at(record, 16) as i64;
            let delta = next_offset.wrapping_sub(offset);
            encoded.push(((delta & 15) as u8) << 3 | 7 | if delta >= 16 { 128 } else { 0 });
            if delta >= 16 {
                uleb(delta >> 4, &mut encoded);
            }
            sleb(next_symbol - symbol, &mut encoded);
            sleb(next_kind - kind, &mut encoded);
            sleb(next_addend.wrapping_sub(addend), &mut encoded);
            (offset, symbol, kind, addend) = (next_offset, next_symbol, next_kind, next_addend);
        }
        let offset = bytes.len() as u64;
        bytes.extend_from_slice(&encoded);
        bytes[header + 4..header + 8].copy_from_slice(&bald_elf_types::SHT_CREL.to_le_bytes());
        bytes[header + 24..header + 32].copy_from_slice(&offset.to_le_bytes());
        bytes[header + 32..header + 40].copy_from_slice(&(encoded.len() as u64).to_le_bytes());
        bytes[header + 48..header + 56].copy_from_slice(&1u64.to_le_bytes());
        bytes[header + 56..header + 64].copy_from_slice(&1u64.to_le_bytes());
    }
    std::fs::write(path, bytes).unwrap();
}

/// LLD #145851: with `-g` CREL objects and `--gdb-index`, an undefined-symbol
/// error came with a bogus "DWARF unit at offset 0x00000000 has unsupported
/// version 0" warning, because the debug info was read without applying its
/// CREL relocations.
#[test]
fn lld_145851_crel_debug_info_gives_no_bogus_dwarf_version_warning() {
    if !host_has(&["cc", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "void f(void);\nint main(void) { f(); return 0; }\n");
    tool(&t, "cc", &["-g", "-O0", "-fno-pie", "-c", "a.c", "-o", "a.o"]);
    compact_relocations(&t.path("a.o"));
    assert!(readelf(&t, &["-SW"], "a.o").contains("debug_info"));
    let out = link(&t, &["--gdb-index", "-e", "main", "a.o", "-o", "a.out"]);
    assert_diagnosed(&out, &["undefined symbol", "f"]);
    let text = stderr(&out);
    assert!(!text.contains("unsupported version"), "bogus DWARF warning:\n{text}");
}
