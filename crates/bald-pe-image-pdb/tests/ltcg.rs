use bald_coff::CoffObject;
use bald_pe_comdat::Comdat;
use bald_pe_image_pdb::ltcg::owners;
use bald_pe_msvc_ltcg::split;
use bald_pe_write_types::InputSectionId;

fn put(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

/// Two compilands, one untyped and one PCH provider, then `rest`: more
/// sections with the symbols that their relocations name. Every section
/// that is not a debug one has the symbol of its own number.
fn object_with(rest: &[(&[u8], &[u8], &[u32])]) -> Vec<u8> {
    let first = [4u32, 0xf1, 10, 0x11010008, 0, 97].map(u32::to_le_bytes).concat();
    let mut second = first.clone();
    second[20] = b'b';
    let precompiled = 4u32.to_le_bytes();
    let mut sections: Vec<(&[u8], &[u8], &[u32])> =
        vec![(b".debug$S", &first, &[]), (b".debug$S", &second, &[]), (b".debug$P", &precompiled, &[])];
    sections.extend(rest);
    let mut obj = vec![0; 20 + sections.len() * 40];
    obj[..4].copy_from_slice(&[0x64, 0x86, sections.len() as u8, 0]);
    for (i, (name, data, relocs)) in sections.iter().enumerate() {
        let at = 20 + i * 40;
        obj[at..at + name.len()].copy_from_slice(name);
        let offset = obj.len() as u32;
        put(&mut obj, at + 16, data.len() as u32);
        put(&mut obj, at + 20, offset);
        put(&mut obj, at + 24, offset + data.len() as u32);
        put(&mut obj, at + 36, 0x4210_0040);
        obj[at + 32] = relocs.len() as u8;
        obj.extend_from_slice(data);
        for symbol in *relocs {
            obj.extend_from_slice(&[0; 4]);
            obj.extend_from_slice(&symbol.to_le_bytes());
            obj.extend_from_slice(&[0xb, 0]);
        }
    }
    let table = obj.len() as u32;
    put(&mut obj, 8, table);
    put(&mut obj, 12, sections.len() as u32);
    for i in 0..sections.len() as u8 {
        let mut symbol = [0; 18];
        symbol[..2].copy_from_slice(&[b's', b'0' + i]);
        symbol[12] = i + 1;
        symbol[16] = 2;
        obj.extend_from_slice(&symbol);
    }
    obj.extend_from_slice(&4u32.to_le_bytes());
    obj
}

#[test]
fn sections_belong_to_the_module_with_their_symbols() {
    // Two functions, the unwind data of the second, a string, and a stream
    // for each function. The second one's also names the first function.
    let stream = 4u32.to_le_bytes();
    let mut bytes = object_with(&[
        (b".text", &[0xc3], &[]),
        (b".text", &[0xc3], &[]),
        (b".xdata", &[0; 4], &[]),
        (b".rdata", &[0; 4], &[]),
        (b".debug$S", &stream, &[4, 3]),
        (b".debug$S", &stream, &[3]),
    ]);
    let map = [2, 0, 0, 0, 1, 2, 0, 0, 0, 0].map(u32::to_le_bytes).concat();
    let parts = split(&mut bytes, None, None, &map).unwrap();
    // The generated object need not be the first of the PDB's modules.
    let objects = [
        CoffObject::parse("b", &parts[1]).unwrap(),
        CoffObject::parse("generated", &bytes).unwrap(),
        CoffObject::parse("a", &parts[0]).unwrap(),
    ];
    let mut comdats: Vec<Vec<Option<Comdat>>> = objects.iter().map(|o| vec![None; o.sections.len()]).collect();
    comdats[1][5] = Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(4) });
    let (owner, modules) = owners(&objects, &[0, 1, 2], &comdats).unwrap().unwrap();
    assert_eq!(owner, 1);
    // `a` has the first function and `b` the second with its unwind data.
    assert_eq!(modules[3..7], [Some(2), Some(0), Some(0), None]);
    assert_eq!(owners(&objects, &[1], &comdats).unwrap(), None);
}
