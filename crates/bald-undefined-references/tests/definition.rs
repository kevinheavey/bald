#![cfg(target_os = "linux")]
use bald_input_types::FileRef;
use bald_undefined_references::lines::LineCache;

/// Many names lost with a COMDAT copy each searched all symbols of all files.
#[test]
fn definitions_of_many_names_are_the_first_ones() {
    const NAMES: usize = 20_000;
    let temp = tempfile::tempdir().unwrap();
    // The first file only refers to some, or gives them no section; others
    // are in two files, or in none.
    let mut sources = [String::new(), String::new(), String::new()];
    for name in 0..NAMES {
        sources[0] += &match name % 5 {
            0 => format!(".quad f{name}\n"),
            1 => format!(".globl f{name}\nf{name} = {name}\n"),
            _ => String::new(),
        };
        for (file, source) in sources.iter_mut().enumerate().skip(1) {
            if name % 7 != 0 && (name % 3 == 0 || name % 2 == file - 1) {
                *source += &format!(".section s{},\"ax\"\n.globl f{name}\nf{name}: nop\n", name % 11);
            }
        }
    }
    let bytes = [0, 1, 2].map(|file| {
        std::fs::write(temp.path().join("a.s"), &sources[file]).unwrap();
        let output = std::process::Command::new("clang")
            .current_dir(temp.path())
            .args(["-target", "x86_64-linux-gnu", "-c", "a.s", "-o", "a.o"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        std::fs::read(temp.path().join("a.o")).unwrap()
    });
    let storage = bald_input_storage::LinkStorage::new();
    let files: Vec<FileRef<'_>> = (bytes.iter())
        .map(|bytes| {
            &*bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &storage, "a.o", bytes)).unwrap()
        })
        .collect();
    let names: Vec<String> = (0..NAMES).map(|name| format!("f{name}")).collect();
    let wanted = || names.iter().map(|name| name.as_bytes());
    let cache = LineCache::default();
    for (index, name) in names.iter().enumerate() {
        let found = cache.definition(&files, name.as_bytes(), wanted);
        let file = (1..3).find(|file| index % 7 != 0 && (index % 3 == 0 || index % 2 == file - 1));
        assert_eq!(found.map(|(file, _)| file), file, "{name}");
        if let Some((file, section)) = found {
            let object = files[file];
            assert_eq!(object.section_name(&object.sections[section.index()]), format!("s{}", index % 11).as_bytes());
        }
        // The first names are searched for, and then come from the index.
        if index < 100 {
            assert_eq!(LineCache::default().definition(&files, name.as_bytes(), wanted), found);
        }
    }
}
