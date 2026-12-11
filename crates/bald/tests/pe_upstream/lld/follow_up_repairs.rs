//! Behavioral checks for the follow-up PE audit.

use crate::run::cmd;
use std::fs::{self, File, FileTimes};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

case!(long_section_warning_honors_suppression, "COFF/long-section-name.test", &["x86"], &[], |test| {
    test.run(&[cmd(&["yaml2obj", "%s", "-o", "%t.obj"])]);
    test.run(&[cmd(&["lld-link", "/WX", "/entry:main", "%t.obj", "/out:%t.exe"]).fails().error("%t.err")]);
    assert!(String::from_utf8_lossy(&test.read("%t.err")).contains("longer than 8 characters"));
    for flag in ["/IGNORE:longsections", "/LLDMINGW", "/DEBUG:DWARF"] {
        test.run(&[cmd(&["lld-link", "/WX", flag, "/entry:main", "%t.obj", "/out:%t.exe"])]);
        assert!(test.read("%t.exe").starts_with(b"MZ"));
    }
});

case!(pdb_recovers_invalid_procedure_item_ids, "COFF/pdb-invalid-func-type.yaml", &["x86"], &[], |test| {
    test.run(&[cmd(&["cp", "%p/Inputs/pdb-diff-cl.pdb", "."])]);
    for source in ["%s", "%p/pdb-invalid-func-type-2.yaml", "%p/Inputs/pdb-type-server-invalid-path.yaml"] {
        test.run(&[cmd(&["yaml2obj", source, "-o", "main.obj"])]);
        test.run(&[cmd(&[
            "lld-link",
            "/debug",
            "/entry:main",
            "/nodefaultlib",
            "/out:main.exe",
            "/pdb:main.pdb",
            "main.obj",
        ])]);
        test.run(&[cmd(&["llvm-pdbutil", "dump", "-symbols", "main.pdb"]).output("symbols.txt")]);
        let symbols = String::from_utf8(test.read("symbols.txt")).unwrap();
        assert!(symbols.contains("S_GPROC32 [size = 44] `main`"), "{symbols}");
        assert!(symbols.contains("0x0007 (<not translated>)"), "{symbols}");
    }
});

case!(
    weak_anti_dependency_chains_are_rejected_without_relocations,
    "COFF/weak-antidep-chain.test",
    &["x86"],
    &[],
    |test| {
        test.run(&[cmd(&["split-file", "%s", "parts"])]);
        test.cd("parts");
        for (chain, globals, works) in [
            ("chain-bad.s", "globals-bad.s", false),
            ("chain-bad2.s", "globals-bad.s", false),
            ("chain-good.s", "globals-good.s", true),
            ("chain-good2.s", "globals-good.s", true),
        ] {
            test.run(&[cmd(&["llvm-mc", "-triple=x86_64-windows-msvc", "-filetype=obj", chain, "-o", "chain.obj"])]);
            test.run(&[cmd(&[
                "llvm-mc",
                "-triple=x86_64-windows-msvc",
                "-filetype=obj",
                globals,
                "-o",
                "globals.obj",
            ])]);
            let link = cmd(&["lld-link", "/dll", "/noentry", "/out:test.dll", "chain.obj", "globals.obj"]);
            if works {
                test.run(&[link]);
            } else {
                test.run(&[link.fails().error("err.txt")]);
                let error = String::from_utf8(test.read("err.txt")).unwrap();
                assert!(
                    error.contains("undefined symbol") && error.contains("sym") && error.contains("chain.obj"),
                    "{error}"
                );
            }
        }
    }
);

case!(distributed_thinlto_opens_thin_archive_members, "COFF/thinlto-index-only.ll", &["x86", "clang"], &[], |test| {
    fs::create_dir(test.path("members")).unwrap();
    test.run(&[cmd(&["opt", "-thinlto-bc", "%s", "-o", "foo.obj"])]);
    test.run(&[cmd(&["opt", "-thinlto-bc", "%p/Inputs/thinlto.ll", "-o", "members/bar.obj"])]);
    test.run(&[cmd(&["llvm-ar", "rcsT", "members.lib", "members/bar.obj"])]);
    for library in ["members.lib", "/wholearchive:members.lib"] {
        test.run(&[cmd(&["lld-link", "/thinlto-index-only", "/entry:main", "/out:unused.exe", "foo.obj", library])]);
        test.run(&[cmd(&[
            "clang",
            "--target=x86_64-pc-windows-msvc",
            "-Wno-override-module",
            "-x",
            "ir",
            "-O2",
            "-c",
            "-fthinlto-index=foo.obj.thinlto.bc",
            "foo.obj",
            "-o",
            "backend.obj",
        ])]);
        test.run(&[cmd(&["llvm-nm", "backend.obj"]).output("symbols.txt")]);
        assert!(String::from_utf8_lossy(&test.read("symbols.txt")).contains(" T main"));
    }
});

fn cache_objects(path: &Path) -> Vec<PathBuf> {
    fs::read_dir(path)
        .unwrap()
        .flat_map(|entry| {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_dir() {
                cache_objects(&entry.path())
            } else if entry.file_name().to_string_lossy().starts_with("llvmcache-") {
                vec![entry.path()]
            } else {
                Vec::new()
            }
        })
        .collect()
}

case!(thinlto_prunes_expired_inactive_configurations, "COFF/lto-cache.ll", &["x86"], &[], |test| {
    test.run(&[cmd(&["opt", "-module-hash", "-module-summary", "%s", "-o", "main.obj"])]);
    test.run(&[cmd(&["opt", "-module-hash", "-module-summary", "%p/Inputs/lto-cache.ll", "-o", "impl.obj"])]);
    let cache = test.path("cache");
    fs::create_dir(&cache).unwrap();
    let link = [
        "lld-link",
        "/entry:main",
        "/out:main.exe",
        "/lldltocache:cache",
        "/lldltocachepolicy:prune_interval=0s:prune_after=1h",
        "main.obj",
        "impl.obj",
    ];
    test.run(&[cmd(&link)]);
    let old = cache_objects(&cache);
    assert_eq!(old.len(), 2);
    for file in &old {
        File::options()
            .write(true)
            .open(file)
            .unwrap()
            .set_times(FileTimes::new().set_accessed(SystemTime::UNIX_EPOCH).set_modified(SystemTime::UNIX_EPOCH))
            .unwrap();
    }
    let other = cache.join("other");
    fs::write(&other, b"unrelated").unwrap();
    test.run(&[cmd(&[&link[..], &["/mllvm:-max-devirt-iterations=1"]].concat())]);
    assert!(old.iter().all(|file| !file.exists()));
    assert_eq!(cache_objects(&cache).len(), 2);
    assert_eq!(fs::read(other).unwrap(), b"unrelated");
});
