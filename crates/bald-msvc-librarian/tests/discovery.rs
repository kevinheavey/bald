use bald_msvc_librarian::{Discovery, defaults};
use std::{fs, process::Command};

#[test]
fn names_require_only_the_linker_index_and_new_roots_are_added_once() {
    let work = tempfile::tempdir().unwrap();
    let path = work.path().join("plugins.lib");
    let data =
        bald_pe_implib_archive::write(b"one.obj", &[vec![0; 65536]], &[(b"entry".to_vec(), 0), (b"other".to_vec(), 0)])
            .unwrap();
    fs::write(&path, data).unwrap();
    let extra = defaults(&[], &[work.path().to_owned()], ["/defaultlib:plugins"].into_iter()).unwrap();
    assert_eq!(extra.len(), 1);
    assert!(extra[0].len() < 128);
    let mut cmd = Command::new("link");
    let mut seen = Discovery::default();
    assert!(seen.extend(&mut cmd, vec![path.clone()], &["entry".into()], &["oth*".into()]).unwrap());
    fs::remove_file(&path).unwrap();
    assert!(!seen.extend(&mut cmd, vec![path], &[], &["*".into()]).unwrap());
    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["/include:entry", "/include:other"]);
}

fn thin() -> Vec<u8> {
    fn header(bytes: &mut Vec<u8>, name: &str, size: usize) {
        bytes.extend(format!("{name:<16}{0:<12}{0:<6}{0:<6}{0:<8}{size:<10}`\n", 0).as_bytes());
    }
    let mut archive = bald_ar::THIN_MAGIC.to_vec();
    let names = b"first\0another_definition\0\0";
    let size = 12 + names.len();
    let offset = u32::try_from(68 + size).unwrap();
    header(&mut archive, "/", size);
    for n in [2, offset, offset + 60] {
        archive.extend(n.to_be_bytes());
    }
    archive.extend(names);
    for name in ["first.obj/", "second.obj/"] {
        header(&mut archive, name, 100);
    }
    archive
}

#[test]
fn search_objects_preserve_index_order_and_force_distinct_diagnostics() {
    use bald_coff_archive::{Archive, Member};
    let mut batch = bald_msvc_librarian::lazy::Batch::default();
    let image = batch.prepare(0x8664, 7, "lib.a".as_ref(), "7.lib".into(), &thin()).unwrap().unwrap();
    let parsed = Archive::parse_serial(&image).unwrap();
    assert_eq!(parsed.index.len(), 2);
    for (i, (name, offset)) in parsed.index.iter().enumerate() {
        let Member::Coff(body) = parsed.members.iter().find(|(at, _)| at == offset).unwrap().1 else { panic!() };
        let obj = bald_coff::CoffObject::parse("stub", body).unwrap();
        assert_eq!(&obj.symbol_name(&obj.symbols.at(0)), name);
        let (key, Some(value)) = obj.directives().next().unwrap() else { panic!() };
        assert_eq!(key, b"include");
        assert!(value.ends_with(format!("_7_{i}").as_bytes()));
    }
}
