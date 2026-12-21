use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_types::{EM_AARCH64, EM_PPC64, EM_X86_64, SHF_EXECINSTR, SHT_PROGBITS, SHT_STRTAB};
use bald_input_fingerprint::fingerprint;

// A PROGBITS section and the name table. Allow shared suffixes and
// offsets past the end so we can exercise the same fallback as the view.
fn image(machine: u16, names: &[u8], offset: u32) -> Vec<u8> {
    let mut data = vec![0; 256 + names.len()];
    data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut data, 16, 1u16);
    Le::put_at(&mut data, 18, machine);
    Le::put_at(&mut data, 20, 1u32);
    Le::put_at(&mut data, 40, 64u64);
    Le::put_at(&mut data, 52, 64u16);
    Le::put_at(&mut data, 58, 64u16);
    Le::put_at(&mut data, 60, 3u16);
    Le::put_at(&mut data, 62, 2u16);
    Le::put_at(&mut data, 128, offset);
    Le::put_at(&mut data, 132, SHT_PROGBITS);
    Le::put_at(&mut data, 136, SHF_EXECINSTR);
    Le::put_at(&mut data, 196, SHT_STRTAB);
    Le::put_at(&mut data, 216, 256u64);
    Le::put_at(&mut data, 224, names.len() as u64);
    data[256..].copy_from_slice(names);
    data
}

#[test]
fn exact_names_require_a_terminator_and_prefixes_stop_at_one() {
    for (name, machine, dotted) in [
        (".eh_frame", EM_X86_64, true),
        (".gnu.warning", EM_X86_64, true),
        (".ctors", EM_X86_64, true),
        (".dtors", EM_X86_64, true),
        (".sframe", EM_X86_64, false),
        (".note.gnu.property", EM_X86_64, false),
        (".riscv.attributes", EM_X86_64, false),
        (".ARM.attributes", EM_AARCH64, false),
        (".opd", EM_PPC64, false),
    ] {
        for (suffix, eligible) in [("", false), (".suffix", !dotted), ("suffix", true)] {
            let names = format!("\0prefix{name}{suffix}\0.text.foo\0");
            let data = image(machine, names.as_bytes(), 7);
            let section = &fingerprint(&data).unwrap().secs[1];
            assert_eq!(section.eligible, eligible, "{name}{suffix}");
            assert!(!section.pad);
        }
    }
    for (names, offset, pad) in [
        (&b"\0.text\0"[..], 1, true),
        (b"\0.text.mangled\0", 1, true),
        (b"\0.tex\0t\0", 1, false),
        (b"\0.text\0", 7, false),
        (b"\0.text\0", u32::MAX, false),
    ] {
        assert_eq!(fingerprint(&image(EM_X86_64, names, offset)).unwrap().secs[1].pad, pad);
    }
    assert!(fingerprint(&image(EM_X86_64, b"\0.text", 1)).is_none());
}
