use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_pe_write_plan::collect_forced_symbols;

/// An i386 object with `directives` that defines `symbols` (of eight bytes).
fn object(directives: &[u8], symbols: &[&[u8; 8]]) -> Vec<u8> {
    let mut bytes = vec![0; 60];
    Le::put_at(&mut bytes, 0, bald_coff_types::IMAGE_FILE_MACHINE_I386);
    Le::put_at(&mut bytes, 2, 1u16);
    Le::put_at(&mut bytes, 8, 60 + directives.len() as u32);
    Le::put_at(&mut bytes, 12, symbols.len() as u32);
    bytes[20..28].copy_from_slice(b".drectve");
    Le::put_at(&mut bytes, 36, directives.len() as u32);
    Le::put_at(&mut bytes, 40, 60u32);
    Le::put_at(&mut bytes, 56, 0x0010_0a00u32);
    bytes.extend_from_slice(directives);
    for &symbol in symbols {
        bytes.extend_from_slice(symbol);
        bytes.extend_from_slice(&[0, 0, 0, 0, 1, 0, 0, 0, 2, 0]);
    }
    bytes.extend_from_slice(&4u32.to_le_bytes());
    bytes
}

#[test]
fn repeated_i386_entries_find_their_c_symbol_once() {
    let filler: Vec<[u8; 8]> = (0..100u32).map(|i| format!("_m{i:06}").into_bytes().try_into().unwrap()).collect();
    let filler: Vec<_> = filler.iter().collect();
    let common = object(b"/entry:start /entry:other /include:_a /entry:?cpp /entry:start", &filler);
    let last =
        object(b"/entry:_start /entry:start /entry:a /entry:b", &[b"_start\0\0", b"__start\0", b"_b\0\0\0\0\0\0"]);
    let mut objects: Vec<_> = (0..20_000).map(|_| CoffObject::parse("common.obj", &common).unwrap()).collect();
    objects.push(CoffObject::parse("last.obj", &last).unwrap());
    let expected: [&[u8]; 7] = [b"_a", b"_start", b"other", b"?cpp", b"__start", b"a", b"_b"];
    assert_eq!(collect_forced_symbols(&objects, false).unwrap(), expected);
    assert_eq!(collect_forced_symbols(&objects, true).unwrap(), [b"_a"]);
}
