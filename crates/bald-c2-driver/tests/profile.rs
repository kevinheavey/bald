use bald_c2_driver::profile::{contribution, merge};
use bald_pdb_msf::msf::Reader;
use bald_pdb_msf_file::write::build_msf_with_block_size;
use bald_pdb_type_server::type_server::named_stream;
use std::fs;

const X64: u16 = 0x8664;

fn database(counts: usize) -> Vec<u8> {
    let mut streams = vec![Vec::new(); 10];
    streams[0] = vec![0; 32]; // C2 leaves its previous MSF directory here.
    streams[1] = bald_pdb_model::info_stream([8; 16], &[("/pogo/header".into(), 6)]).unwrap();
    streams[1].extend_from_slice(&12345u32.to_le_bytes()); // Preserve unknown feature words.
    let mut info = vec![0; 288];
    info[..8].copy_from_slice(b"POGO,\0\0\0");
    info[12..14].copy_from_slice(&X64.to_le_bytes());
    info[20] = 66;
    streams[6] = info;
    streams[9] = vec![7; counts];
    bald_test_support_par::par(|par| build_msf_with_block_size(par, &streams, 512).unwrap())
}

#[test]
fn training_patches_only_requested_fields_and_keeps_the_utf8_stem() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("café 東京🍋.pgd");
    let mut expected = database(640);
    fs::write(&path, &expected).unwrap();
    let start = Reader::new(&expected).unwrap().stream_runs(6).unwrap()[0].0;
    let object = bald_test_support_par::par(|par| {
        contribution(
            par,
            &path,
            X64,
            [None, Some(987654)],
            Some(&["--flavor", "lld-link", "/opt:ref", "a b🍋.obj"]),
            ["a b🍋.obj"],
        )
    })
    .unwrap();
    expected[start + 284..start + 288].copy_from_slice(&987654u32.to_le_bytes());
    let actual = fs::read(path).unwrap();
    let reader = Reader::new(&actual).unwrap();
    bald_test_support_par::par(|par| {
        let original = Reader::new(&expected).unwrap();
        let stream = |i| reader.stream(par, i).unwrap().unwrap();
        assert!(stream(0).is_empty());
        let old_directory_page = original.stream_runs(0).unwrap()[0].0 / 512;
        for map in [512, 1024] {
            assert_ne!(actual[map + old_directory_page / 8] & (1 << (old_directory_page % 8)), 0);
        }
        let info = stream(1);
        assert_eq!(&info[..28], &original.stream(par, 1).unwrap().unwrap()[..28]);
        assert!(info.ends_with(&12345u32.to_le_bytes()));
        assert_eq!(named_stream(&info, b"/pogo/header").unwrap(), Some(6));
        let link = stream(named_stream(&info, b"/pogo/linkinfo").unwrap().unwrap());
        assert_eq!(u32::from_le_bytes(link[..4].try_into().unwrap()) as usize, link.len());
        assert_eq!(link[4..8], 2u32.to_le_bytes());
        let words = link[..24].as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect::<Vec<_>>();
        assert_eq!(&words[2..6], &[12, 13, 0, words[0] / 2 - 1]);
        assert_eq!(
            link[24..],
            "\0\"bald-pe.exe\" \"/opt:ref\" \"a b🍋.obj\"\0\0"
                .encode_utf16()
                .flat_map(u16::to_le_bytes)
                .collect::<Vec<_>>()
        );
        for index in [6, 9] {
            assert_eq!(reader.stream(par, index).unwrap(), original.stream(par, index).unwrap());
        }
    });
    assert_eq!(&object[60 + 284..60 + 288], &987654u32.to_le_bytes());
    assert_eq!(&object[60 + 296..60 + 936], &[7; 640]);
    assert!(object[60 + 936..].starts_with("café 東京🍋\0".as_bytes()));
}

#[test]
fn linkinfo_does_not_grow_on_repeated_use() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("app.pgd");
    fs::write(&path, database(640)).unwrap();
    bald_test_support_par::par(|par| {
        contribution(par, &path, X64, [None; 2], None, []).unwrap();
        let before = fs::read(&path).unwrap();
        contribution(par, &path, X64, [None; 2], None, []).unwrap();
        assert_eq!(fs::read(&path).unwrap(), before);
        for opt in ["/opt:noref", "/opt:ref"] {
            contribution(par, &path, X64, [None; 2], Some(&[opt]), ["second.obj"]).unwrap();
            let data = fs::read(&path).unwrap();
            let reader = Reader::new(&data).unwrap();
            assert_eq!(reader.stream_count(), Reader::new(&before).unwrap().stream_count());
            let link = reader.stream(par, 10).unwrap().unwrap();
            assert_eq!(link, bald_msvc_profile::link_info(&[opt], ["second.obj"]).unwrap());
        }
    });
}

#[test]
fn training_preserves_a_stream_aliased_under_another_name() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bad.pgd");
    let original = database(640);
    bald_test_support_par::par(|par| {
        let reader = Reader::new(&original).unwrap();
        let mut streams =
            (0..reader.stream_count()).map(|index| reader.stream(par, index).unwrap().unwrap()).collect::<Vec<_>>();
        streams[1] =
            bald_pdb_model::info_stream([8; 16], &[("/pogo/linkinfo".into(), 7), ("other".into(), 7)]).unwrap();
        let data = build_msf_with_block_size(par, &streams, 512).unwrap();
        fs::write(&path, &data).unwrap();
        assert!(contribution(par, &path, X64, [None; 2], None, []).is_err());
        assert_eq!(fs::read(&path).unwrap(), data);
    });
}

#[test]
fn malformed_named_stream_map_does_not_publish_partial_metadata() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("app.pgd");
    let mut data = database(640);
    let start = Reader::new(&data).unwrap().stream_runs(1).unwrap()[0].0;
    data[start + 28..start + 32].copy_from_slice(&u32::MAX.to_le_bytes());
    fs::write(&path, &data).unwrap();
    bald_test_support_par::par(|par| {
        assert!(contribution(par, &path, X64, [Some(4096), None], None, []).is_err());
    });
    assert_eq!(fs::read(&path).unwrap(), data);
}

#[test]
fn no_counts_skips_the_external_tool_but_still_validates_the_database() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("app.pgd");
    let mut data = database(640);
    fs::write(&path, &data).unwrap();
    merge(&path, X64).unwrap();
    assert!(merge(&path, 0xaa64).unwrap_err().to_string().contains("0x8664 does not match target 0xaa64"));
    let start = Reader::new(&data).unwrap().stream_runs(6).unwrap()[0].0;
    data[start + 4] = 45;
    fs::write(&path, &data).unwrap();
    assert!(merge(&path, X64).unwrap_err().to_string().contains("version 45"));
    assert_eq!(fs::read(&path).unwrap(), data);
    data[start + 4] = 44;
    data[start + 19] = 0x10;
    fs::write(&path, data).unwrap();
    assert!(merge(&path, X64).unwrap_err().to_string().contains("no execution counts merged"));
}

#[test]
fn invalid_or_aliased_tables_do_not_modify_the_database() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("app.pgd");
    for counts in [512, 640] {
        let mut data = database(counts);
        if counts == 640 {
            // Skip the old directory and name map, then alias the counters to the header.
            let word = |i| u32::from_le_bytes(data[i..i + 4].try_into().unwrap()) as usize;
            let directory = word(word(52) * 512) * 512;
            let first = directory + 4 + 10 * 4 + 8;
            data.copy_within(first..first + 4, first + 4);
        }
        fs::write(&path, &data).unwrap();
        let error = bald_test_support_par::par(|par| contribution(par, &path, X64, [Some(1234), None], None, []))
            .unwrap_err()
            .to_string();
        assert!(error.contains(if counts == 640 { "aliased" } else { "counter table" }), "{error}");
        assert_eq!(fs::read(&path).unwrap(), data);
    }
}

#[test]
fn check_training_arguments_before_merging_counts() {
    use bald_c2_driver::profile::merge_for_link;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("app.pgd");
    fs::write(&path, database(640)).unwrap();
    let check = |args: &[&str], input: &str| merge_for_link(&path, X64, Some(args), [input], None);
    assert!(!check(&["/OPT:REF"], "old.obj").unwrap());
    bald_test_support_par::par(|par| {
        contribution(par, &path, X64, [None; 2], Some(&["/opt:ref", "/GENPROFILE"]), ["a b.obj"])
    })
    .unwrap();
    assert!(!check(&["/USEPROFILE", "-OPT:REF", "/debug"], "new.obj").unwrap());
    assert!(!check(&["/LTCG:PGUPDATE"], "new.obj").unwrap());
    assert!(!check(&["/LTCG:PGO"], "A B.OBJ").unwrap());
    fs::write(dir.path().join("app!1.pgc"), []).unwrap();
    for (flag, code) in [("/include:main", "LNK1268"), ("/opt:ref,icf", "LNK1268"), ("/ltcg:pgoptimize", "LNK1269")] {
        assert!(check(&[flag], "new.obj").unwrap_err().to_string().contains(code));
    }
}

#[cfg(unix)]
#[test]
fn wine_profile_paths_and_merger_use_the_same_database() {
    use bald_c2_driver::profile::{compiler_path, merge_if_needed};
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;
    if let Some(file) = std::env::var_os("BALD_TEST_WINE_DATABASE") {
        assert!(merge_if_needed(Path::new(&file), X64).unwrap());
        return;
    }
    assert_eq!(compiler_path(Path::new("/work/東京 a.pgd")).unwrap(), Path::new(r"Z:\work\東京 a.pgd"));
    assert!(compiler_path(Path::new(r"/work/bad\name.pgd")).is_err());
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path();
    let path = work.join("Training Data.pgd");
    fs::write(&path, database(640)).unwrap();
    fs::write(work.join("app!1.pgc"), []).unwrap();
    let wine = work.join("wine64");
    fs::write(
        &wine,
        r#"#!/bin/sh
test "$#" = 3 && test "$1" = "$PWD/pgomgr.exe" && test "$2" = /merge && test "$3" = "$EXPECTED" || exit 2
echo ok > merged
"#,
    )
    .unwrap();
    fs::set_permissions(&wine, fs::Permissions::from_mode(0o755)).unwrap();
    for tool in [work.join("c2.dll"), compiler_path(&work.join("c2.dll")).unwrap()] {
        let result = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "wine_profile_paths_and_merger_use_the_same_database"])
            .env("BALD_TEST_WINE_DATABASE", &path)
            .env("PATH", work)
            .env("BALD_C2_DLL", tool)
            .env("EXPECTED", compiler_path(&path).unwrap())
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        fs::remove_file(work.join("merged")).unwrap();
    }
}

#[test]
fn large_history_cache_reduces_reads_and_invalidates_on_clear() {
    use bald_file_ranges::FileRanges;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("retained.pgd");
    let base = dir.path().join("state");
    let mut streams = vec![Vec::new(); 13];
    for n in 1..=2048u64 {
        let mut entry = [0; 40];
        entry[8..16].copy_from_slice(&n.to_le_bytes());
        entry[16..32].fill(1);
        entry[32] = 1;
        streams[12].extend_from_slice(&entry);
    }
    let save = |streams: &[Vec<u8>]| {
        let msf = bald_test_support_par::par(|par| build_msf_with_block_size(par, streams, 512).unwrap());
        fs::write(&path, msf).unwrap();
    };
    let count = || {
        let file = FileRanges::open(&path).unwrap();
        let reader = Reader::from_ranges(&file).unwrap();
        bald_c2_artifacts::profile::history(&file, &reader, Some(&base), &path).map(|runs| runs.len())
    };
    save(&streams);
    std::thread::sleep(std::time::Duration::from_millis(2100));
    assert_eq!(count(), Some(2048));
    let artifact = base.with_added_extension("c2runs");
    if artifact.exists() {
        assert_eq!(artifact.metadata().unwrap().len(), 40 + 2048 * 24);
        assert_eq!(count(), Some(2048));
        fs::OpenOptions::new().write(true).open(&artifact).unwrap().set_len(46).unwrap();
        assert_eq!(count(), Some(2048));
    }
    let last = streams[12].len() - 8;
    streams[12][last] = 0;
    save(&streams);
    assert_eq!(count(), Some(0));
    streams[12][last] = 9;
    save(&streams);
    assert_eq!(count(), None);
}

#[test]
fn profile_destination_cannot_alias_a_declared_input_or_output() {
    use bald_c2_driver::profile::check_paths;
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("state.pgd");
    let path = dir.path().join("main.obj");
    let child = dir.path().join("child");
    fs::create_dir(&child).unwrap();
    assert!(check_paths(&db)(&child.join("../state.pgd")).is_err());
    fs::write(&path, b"input").unwrap();
    fs::hard_link(&path, &db).unwrap();
    assert!(check_paths(&db)(&path).is_err());
    fs::remove_file(&db).unwrap();
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&path, &db).unwrap();
        assert!(check_paths(&db)(&path).is_err());
        fs::remove_file(&db).unwrap();
        std::os::unix::fs::symlink(&child, dir.path().join("alias")).unwrap();
        assert!(check_paths(&child.join("out.pdb"))(&dir.path().join("alias/out.pdb")).is_err());
    }
    fs::write(&db, b"other").unwrap();
    assert!(check_paths(&db)(&path).is_ok());
    assert_eq!(fs::read(&path).unwrap(), b"input");
}
