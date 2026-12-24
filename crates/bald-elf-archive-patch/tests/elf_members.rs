use bald_elf_archive_patch::archive_records;
use bald_input_name::NoteTime;
use bald_input_note::Note;

fn archive(members: &[(&str, &[u8])]) -> Vec<u8> {
    let mut data = b"!<arch>\n".to_vec();
    for (name, body) in members {
        data.extend(format!("{name:<16}{:<32}{:<10}`\n", "", body.len()).bytes());
        data.extend(*body);
        data.resize(data.len().next_multiple_of(2), b'\n');
    }
    data
}

fn records(data: &[u8]) -> usize {
    let note = Note {
        path: "library.a".into(),
        data,
        size: data.len() as u64,
        time: NoteTime { mtime_ns: 3, stamp: 4 },
        stable: true,
        racy: false,
        content_hash: Default::default(),
    };
    archive_records(&[note]).len()
}

/// Only an archive that holds an ELF object needs a membership proof.
#[test]
fn an_archive_is_recorded_for_an_elf_member() {
    let index: (&str, &[u8]) = ("/", b"\0\0\0\0");
    let elf: (&str, &[u8]) = ("a.o/", b"\x7fELF\x02");
    assert_eq!(records(&archive(&[index, ("rmeta/", b"odd"), elf])), 1);
    assert_eq!(records(&archive(&[index, ("#1/4", b"a.o\0\x7fELF")])), 1);
    assert_eq!(records(&archive(&[index, ("#1/4", b"a.o\0d\x86")])), 0);
    assert_eq!(records(&archive(&[index, ("a.o/", b"d\x86\x7fELF"), ("b.o/", b"")])), 0);
    assert_eq!(records(&archive(&[])), 0);
}
