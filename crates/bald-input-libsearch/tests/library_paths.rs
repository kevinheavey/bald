use bald_args_common::{Input, InputKind};
use bald_input_cache_state::CacheRecorder;
use bald_input_libsearch::{LibrarySearch, Target};
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use std::path::PathBuf;

/// The original search: stat every candidate in order.
fn probed(dirs: &[PathBuf], name: &str, static_mode: bool) -> Option<PathBuf> {
    if let Some(exact) = name.strip_prefix(':') {
        return dirs.iter().map(|dir| dir.join(exact)).find(|p| p.exists());
    }
    dirs.iter().find_map(|dir| {
        let so = dir.join(format!("lib{name}.so"));
        let a = dir.join(format!("lib{name}.a"));
        (!static_mode && so.exists()).then_some(so).or_else(|| a.exists().then_some(a))
    })
}

#[test]
fn listings_match_stat_probing() {
    let root = tempfile::tempdir().unwrap();
    let mut dirs = Vec::new();
    for d in 0..4 {
        let dir = root.path().join(format!("d{d}"));
        std::fs::create_dir(&dir).unwrap();
        dirs.push(dir);
    }
    dirs.push(root.path().join("missing"));
    std::fs::write(dirs[1].join("liba.a"), b"").unwrap();
    std::fs::write(dirs[2].join("liba.so"), b"").unwrap();
    std::fs::write(dirs[0].join("libb.so"), b"").unwrap();
    std::fs::create_dir(dirs[3].join("sub")).unwrap();
    std::fs::write(dirs[3].join("sub/libc.a"), b"").unwrap();
    std::fs::write(dirs[3].join("exact.o"), b"").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(root.path().join("nowhere"), dirs[0].join("libd.so")).unwrap();
    std::fs::write(dirs[2].join("libd.so"), b"").unwrap();
    let storage = LinkStorage::new();
    let context = InputContext::new(&storage, Default::default(), false, false, None);
    let mut header = [0; 20];
    header[..6].copy_from_slice(b"\x7fELF\x02\x01");
    header[16] = 1;
    header[18] = 62;
    let x86 = Target::of(&header).unwrap();
    for target in [None, Some(x86)] {
        let search = LibrarySearch::new(&dirs).with_target(target);
        // Repeat past the threshold so both probing and listings answer.
        for _ in 0..128 {
            for name in ["a", "b", "c", ":sub/libc.a", ":exact.o", "d", "missing", ":nope"] {
                for static_mode in [false, true] {
                    assert_eq!(
                        bald_test_support_par::par(|par| search.find(par, &context, name, static_mode)).ok(),
                        probed(&dirs, name, static_mode),
                        "-l{name} static={static_mode} target={target:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn the_next_link_rechecks_a_repeated_library() {
    let dir = tempfile::tempdir().unwrap();
    let dirs = [dir.path().to_owned()];
    let shared = dirs[0].join("libfoo.so");
    let archive = dirs[0].join("libfoo.a");
    std::fs::write(&shared, []).unwrap();
    std::fs::write(&archive, []).unwrap();
    let input = Input {
        kind: InputKind::Lib("foo".to_owned()),
        direct: false,
        script_applied: false,
        as_needed: false,
        copy_needed: false,
        whole_archive: false,
        weak: false,
        lazy: false,
        binary: false,
        link_static: false,
        group: 0,
    };
    let inputs = [input.clone(), input];
    let select = || {
        let storage = LinkStorage::new();
        let context = InputContext::new(&storage, CacheRecorder::disabled(), false, false, None);
        let search = LibrarySearch::for_inputs(&dirs, &context, &inputs);
        let find = |mode| bald_test_support_par::par(|par| search.find(par, &context, "foo", mode)).unwrap();
        assert_eq!(find(true), archive);
        let found = find(false);
        assert_eq!(find(false), found);
        found
    };
    assert_eq!(select(), shared);
    std::fs::remove_file(&shared).unwrap();
    assert_eq!(select(), archive);
}
