use bald_elf_replace_elf::{SYMBOL_SIZE, first_risked};
use bald_input_types::GsymMeta;

/// A symbol table of a null entry, one local and the globals `names`
/// (defined unless named `undefined`), and its string table.
fn tables(names: &[&str]) -> (Vec<u8>, Vec<u8>) {
    let (mut symtab, mut strtab) = (vec![0; SYMBOL_SIZE * 2], vec![0]);
    for name in names {
        let at = symtab.len();
        symtab.resize(at + SYMBOL_SIZE, 0);
        symtab[at..at + 4].copy_from_slice(&(strtab.len() as u32).to_le_bytes());
        symtab[at + 4] = 1 << 4;
        let section: u16 = if *name == "undefined" { 0 } else { 1 };
        symtab[at + 6..at + 8].copy_from_slice(&section.to_le_bytes());
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
    }
    (symtab, strtab)
}

fn confirm(name: &[u8]) -> u64 {
    name.iter().fold(7, |hash, &byte| hash * 31 + u64::from(byte))
}

fn meta(name: &str, flags: u32) -> GsymMeta {
    GsymMeta { len: name.len() as u32, flags, h: 0, c: confirm(name.as_bytes()) }
}

#[test]
fn a_whole_record_answers_and_anything_less_is_read() {
    let (symtab, strtab) = tables(&["kept", "undefined", "goes"]);
    let tables = (symtab.as_slice(), strtab.as_slice(), 2);
    let risky = |hash| hash == confirm(b"goes");
    let defined = 1 << 20;
    let whole = [meta("kept", defined), meta("undefined", 0), meta("goes", defined)];
    // Read, with or without a record: the name at risk is found.
    assert_eq!(first_risked(tables, None, confirm, risky), Ok(Some(&b"goes"[..])));
    assert_eq!(first_risked(tables, Some(&whole), confirm, risky), Ok(Some(&b"goes"[..])));
    // A whole record of no definition at risk answers without a name read.
    let safe = [meta("kept", defined), meta("undefined", 0), meta("other", defined)];
    let unread = |_: &[u8]| -> u64 { panic!("a name was read") };
    assert_eq!(first_risked(tables, Some(&safe), unread, risky), Ok(None));
    // A record missing a global, or of a versioned name, is not trusted.
    assert_eq!(first_risked(tables, Some(&safe[..2]), confirm, risky), Ok(Some(&b"goes"[..])));
    let versioned = [meta("kept", defined | GsymMeta::DEFAULT_VERSION), meta("undefined", 0), meta("other", defined)];
    assert_eq!(first_risked(tables, Some(&versioned), confirm, risky), Ok(Some(&b"goes"[..])));
    // An undefined name is never at risk.
    assert_eq!(first_risked(tables, None, confirm, |hash| hash == confirm(b"undefined")), Ok(None));
}
