use super::*;
use std::collections::BTreeMap;

/// A shared object with only a dynamic section and its strings.
fn shared(tags: &[(u64, &str)]) -> Vec<u8> {
    let mut strings = vec![0];
    let mut rows = Vec::new();
    for (tag, text) in tags {
        rows.extend(tag.to_le_bytes());
        rows.extend((strings.len() as u64).to_le_bytes());
        strings.extend(text.bytes().chain([0]));
    }
    rows.extend([0; 16]);
    let mut file = b"\x7fELF\x02\x01\x01".to_vec();
    file.resize(64, 0);
    file[16] = 3;
    file[18] = 62;
    file[60] = 3;
    let (first, second) = (64, 64 + rows.len());
    let table = second + strings.len();
    file[40..48].copy_from_slice(&(table as u64).to_le_bytes());
    file.extend(&rows);
    file.extend(&strings);
    for (kind, start, size, link) in [(0u32, 0, 0, 0u32), (6, first, rows.len(), 2), (3, second, strings.len(), 0)] {
        let mut row = [0; 64];
        row[4..8].copy_from_slice(&kind.to_le_bytes());
        row[24..32].copy_from_slice(&(start as u64).to_le_bytes());
        row[32..40].copy_from_slice(&(size as u64).to_le_bytes());
        row[40..44].copy_from_slice(&link.to_le_bytes());
        file.extend(row);
    }
    file
}

/// The files that the search opens, and whether each one exists.
fn opened(command: &str, inputs: &[(&str, Vec<u8>)], disk: &[(&str, Vec<u8>)]) -> Vec<(String, bool)> {
    let disk: BTreeMap<_, _> = disk.iter().map(|(path, bytes)| (Path::new(path), bytes)).collect();
    let mut seen = Vec::new();
    let read = |path: &Path| {
        let found = disk.get(path);
        seen.push((path.display().to_string(), found.is_some()));
        found.map(|bytes| bytes.to_vec()).ok_or_else(|| io::ErrorKind::NotFound.into())
    };
    let words: Vec<_> = command.split_whitespace().map(String::from).collect();
    let inputs = inputs.iter().map(|(path, bytes)| (Path::new(path), bytes.as_slice()));
    follow(Path::new("/work"), &words, inputs, read).unwrap();
    seen
}

#[test]
fn needed_libraries_are_followed_through_the_paths_of_each_file() {
    let outer = shared(&[(14, "outer.so"), (1, "inner.so"), (1, "given.so"), (29, "$ORIGIN/sub"), (15, "/unused")]);
    let inner = shared(&[(1, "leaf.so"), (1, "outer.so"), (15, "${ORIGIN}/../deep")]);
    let disk = [
        ("/work/first/inner.so", b"INPUT(x.o)".to_vec()),
        ("/work/sub/inner.so", inner),
        ("/work/sub/../deep/leaf.so", shared(&[])),
    ];
    // An object is no library, and a file without a SONAME goes by its own name.
    let inputs = [("/work/main.o", b"\x7fELF".to_vec()), ("/work/outer.so", outer), ("/work/given.so", shared(&[]))];
    let seen = opened("-rpath-link none main.o --rpath=first", &inputs, &disk);
    let expected = [
        ("/work/none/inner.so", false),
        ("/work/first/inner.so", true),
        ("/work/sub/inner.so", true),
        ("/work/none/leaf.so", false),
        ("/work/first/leaf.so", false),
        ("/work/sub/../deep/leaf.so", true),
    ];
    assert_eq!(seen, expected.map(|(path, found)| (path.to_owned(), found)));
    assert_eq!(opened("-shared -rpath first", &inputs, &disk), []);
}

#[test]
fn a_library_that_is_nowhere_is_looked_for_in_the_usual_directories() {
    let user = shared(&[(14, "a.so"), (1, "gone.so")]);
    let inputs = [("/work/a.so", user.clone()), ("/work/b.so", user)];
    let seen = opened("--sysroot=/target/ -pie", &inputs, &[]);
    assert_eq!(seen.len(), DIRECTORIES.len());
    assert_eq!(seen[0], ("/target/usr/local/lib/x86_64-linux-gnu/gone.so".to_owned(), false));
}

#[test]
fn damaged_files_and_programs_are_passed_over() {
    let good = shared(&[(14, "a.so"), (1, "b.so")]);
    let path = Path::new("/a.so");
    assert!(Library::read(path, &good).is_some());
    for length in 0..good.len() {
        assert!(Library::read(path, &good[..length]).is_none_or(|library| library.needed.len() <= 1));
    }
    let mut pie = shared(&[(0x6fff_fffb, "")]);
    pie[64 + 8..64 + 16].copy_from_slice(&0x0800_0001u64.to_le_bytes());
    assert!(Library::read(path, &pie).is_none());
}
