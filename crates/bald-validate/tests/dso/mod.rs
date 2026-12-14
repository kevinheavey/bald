use bald_validate::Error;
use bald_validate_capture::Replay;

pub fn section<'a>(image: &'a [u8], name: &[u8]) -> bald_validate_elf::Section<'a> {
    *bald_validate_elf::parse_pie(image).unwrap().sections.iter().find(|s| s.name == name).unwrap()
}

pub fn slot(image: &[u8], name: &[u8]) -> (u64, u64) {
    let elf = bald_validate_elf::parse_pie(image).unwrap();
    let symbol = elf.symbols.iter().find(|s| s.name == name).unwrap();
    (symbol.value, symbol.size)
}

pub fn damage(history: &mut bald_validate::HostedHistory, link: &mut Replay, offset: u64, bytes: &[u8], reason: &str) {
    let range = offset as usize..offset as usize + bytes.len();
    let old = link.image[range.clone()].to_vec();
    assert_ne!(old, bytes);
    link.image[range.clone()].copy_from_slice(bytes);
    let err = history.validate(link).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason}, got {err}");
    link.image[range].copy_from_slice(&old);
}
