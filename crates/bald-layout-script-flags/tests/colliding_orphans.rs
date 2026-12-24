#![cfg(target_os = "linux")]
use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
use bald_input_types::FileRef;
use bald_layout_script_flags::orphans::Classes;
use bald_layout_script_types::OutSecs;

/// Every description shares its name with an orphan and holds other inputs,
/// whose class decides whether the orphan joins it.
#[test]
fn many_orphans_find_the_class_of_the_description_of_their_name() {
    const COUNT: usize = 4_000;
    let temp = tempfile::tempdir().unwrap();
    let mut source = String::new();
    let mut body = String::new();
    for index in 0..COUNT {
        // The first input gives the type, whichever pattern takes it.
        let (first, second) = if index % 2 == 0 { ("progbits", "nobits") } else { ("nobits", "progbits") };
        source += &format!(".section sec{index},\"aw\"\n.zero 8\n.section a{index},\"aw\",@{first}\n.zero 8\n");
        source += &format!(".section b{index},\"aw\",@{second}\n.zero 8\n");
        body += &format!("sec{index} : {{ *(b{index}) *(a{index}) }}\n");
    }
    std::fs::write(temp.path().join("a.s"), source).unwrap();
    let output = std::process::Command::new("clang")
        .current_dir(temp.path())
        .args(["-target", "x86_64-linux-gnu", "-c", "a.s", "-o", "a.o"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let bytes = std::fs::read(temp.path().join("a.o")).unwrap();
    let storage = bald_input_storage::LinkStorage::new();
    let files: Vec<FileRef<'_>> =
        vec![&*bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &storage, "a.o", &bytes)).unwrap()];
    let script = bald_script_parse::parse(&format!("SECTIONS {{ {body} }}")).unwrap().sections.unwrap();
    let discarded = [None];
    let classes = Classes::new(&script, &files, &discarded);
    let mut outputs = OutSecs::default();
    for index in 0..COUNT {
        let name = format!("sec{index}");
        let flags = SHF_ALLOC | SHF_WRITE;
        let host = outputs.get_script_sec(name.as_bytes(), flags, SHT_PROGBITS, index);
        for (kind, joins) in [(SHT_PROGBITS, index % 2 == 0), (SHT_NOBITS, false)] {
            let section = classes.section(&mut outputs, name.as_bytes(), flags, kind, false);
            assert_eq!(section == host, joins, "{name} {kind}");
        }
    }
}
