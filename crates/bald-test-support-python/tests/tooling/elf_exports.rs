use std::fs;

use serde_json::json;

use super::evaluate;

#[test]
#[ignore = "requires managed Python"]
fn bindings_visibility_endianness_and_osabi() {
    let temporary = tempfile::tempdir().unwrap();
    let path = temporary.path().join("test.elf");
    for wide in [false, true] {
        for little in [false, true] {
            for abi in [0, 3] {
                fs::write(&path, image(wide, little, abi)).unwrap();
                let exports = evaluate(
                    "from elf_exports import dynamic_exports\nresult = sorted(dynamic_exports(data))",
                    json!(path),
                );
                assert_eq!(
                    exports,
                    json!(["global", "ifunc", "protected", "unique", "weak"]),
                    "wide={wide} little={little} abi={abi}"
                );
            }
        }
    }
}

fn image(wide: bool, little: bool, abi: u8) -> Vec<u8> {
    let mut bytes = vec![0; 1024];
    bytes[..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 1 + u8::from(wide), if little { 1 } else { 2 }, 1, abi]);
    let mut put = |offset: usize, width: usize, value: u64| {
        let value = if little { value.to_le_bytes() } else { value.to_be_bytes() };
        bytes[offset..offset + width].copy_from_slice(if little { &value[..width] } else { &value[8 - width..] });
    };
    let word = if wide { 8 } else { 4 };
    let header_size = if wide { 64 } else { 52 };
    let section_size = if wide { 64 } else { 40 };
    let stride = if wide { 24 } else { 16 };
    put(16, 2, 3);
    put(18, 2, 62);
    put(20, 4, 1);
    put(24 + 2 * word, word, 128);
    put(header_size - 12, 2, header_size as u64);
    put(header_size - 6, 2, section_size as u64);
    put(header_size - 4, 2, 3);

    let strings = b"\0global\0unique\0weak\0hidden\0local\0undefined\0protected\0ifunc\0";
    let strtab = 128 + section_size;
    let dynsym = strtab + section_size;
    for (section, kind, offset, size, link, alignment, entry) in
        [(strtab, 3, 400, strings.len(), 0, 1, 0), (dynsym, 11, 512, 9 * stride, 1, 8, stride)]
    {
        put(section + 4, 4, kind);
        put(section + 8 + 2 * word, word, offset);
        put(section + 8 + 3 * word, word, size as u64);
        put(section + 8 + 4 * word, 4, link);
        put(section + 16 + 4 * word, word, alignment);
        put(section + 16 + 5 * word, word, entry as u64);
    }

    for (i, (name, binding, kind, visibility, index)) in [
        ("global", 1, 1, 0, 1),
        ("unique", 10, 1, 0, 1),
        ("weak", 2, 1, 0, 1),
        ("hidden", 1, 1, 2, 1),
        ("local", 0, 1, 0, 1),
        ("undefined", 1, 1, 0, 0),
        ("protected", 1, 1, 3, 1),
        ("ifunc", 1, 10, 0, 1),
    ]
    .into_iter()
    .enumerate()
    {
        let offset = 512 + (i + 1) * stride;
        let name = strings.windows(name.len()).position(|chars| chars == name.as_bytes()).unwrap();
        let info = if wide { 4 } else { 12 };
        put(offset, 4, name as u64);
        put(offset + info, 1, binding << 4 | kind);
        put(offset + info + 1, 1, visibility);
        put(offset + info + 2, 2, index);
        put(offset + if wide { 16 } else { 8 }, word, 4);
    }
    bytes[400..400 + strings.len()].copy_from_slice(strings);
    bytes
}
