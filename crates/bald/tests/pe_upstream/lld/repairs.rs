//! PE regressions whose upstream cases also assert LLD-specific output.

use crate::run::cmd;

case!(inferasanlibs_accepts_bare_and_disabled, "COFF/inferasanlibs.test", &["x86"], &[], |test| {
    test.run(&[cmd(&["yaml2obj", "%p/Inputs/ret42.yaml", "-o", "%t.obj"])]);
    test.run(&[cmd(&["lld-link", "/entry:main", "%t.obj", "/out:%t.on.exe", "/inferasanlibs"])]);
    test.run(&[cmd(&["lld-link", "/entry:main", "%t.obj", "/out:%t.off.exe", "/inferasanlibs:no"])]);
    assert!(test.read("%t.on.exe").starts_with(b"MZ"));
    assert!(test.read("%t.off.exe").starts_with(b"MZ"));
});

case!(source_date_epoch_validates_pe_timestamp, "COFF/timestamp.test", &["x86"], &[], |test| {
    test.run(&[cmd(&["yaml2obj", "%p/Inputs/ret42.yaml", "-o", "%t.obj"])]);
    test.run(&[cmd(&["lld-link", "/entry:main", "%t.obj", "/out:%t.exe"])
        .env(&[("SOURCE_DATE_EPOCH", "4294967296")])
        .fails()
        .error("%t.err")]);
    assert!(String::from_utf8_lossy(&test.read("%t.err")).contains("invalid SOURCE_DATE_EPOCH timestamp"));
    test.run(&[
        cmd(&["lld-link", "/entry:main", "%t.obj", "/out:%t.max.exe"]).env(&[("SOURCE_DATE_EPOCH", "4294967295")])
    ]);
    test.run(&[cmd(&["lld-link", "/entry:main", "%t.obj", "/timestamp:7", "/out:%t.override.exe"])
        .env(&[("SOURCE_DATE_EPOCH", "4294967296")])]);
    for (path, expected) in [("%t.max.exe", u32::MAX), ("%t.override.exe", 7)] {
        let image = test.read(path);
        let pe = u32::from_le_bytes(image[0x3c..0x40].try_into().unwrap()) as usize;
        assert_eq!(u32::from_le_bytes(image[pe + 8..pe + 12].try_into().unwrap()), expected);
    }
});

case!(empty_section_declaration_contributes_alignment, "COFF/empty-section-decl.yaml", &["x86"], &[], |test| {
    test.run(&[cmd(&["yaml2obj", "%s", "-o", "%t.obj"])]);
    test.run(&[cmd(&["lld-link", "/dll", "/noentry", "/subsystem:console", "%t.obj", "/out:%t.dll"])]);
    test.run(&[cmd(&["llvm-objdump", "-s", "%t.dll"]), cmd(&["FileCheck", "%s"])]);
});

case!(reproduction_replays_pdb_stream_contents, "COFF/linkrepro-pdb.test", &["x86", "gnutar"], &[], |test| {
    test.run(&[cmd(&["yaml2obj", "%p/Inputs/ret42.yaml", "-o", "main.obj"])]);
    test.run(&[cmd(&["cp", "%p/Inputs/stream.txt", "stream.txt"])]);
    test.run(&[cmd(&[
        "lld-link",
        "/entry:main",
        "/debug",
        "/pdb:original.pdb",
        "/out:original.exe",
        "main.obj",
        "/pdbstream:srcsrv=stream.txt",
        "/reproduce:repro.tar",
    ])]);
    test.run(&[cmd(&["tar", "xf", "repro.tar"])]);
    test.run(&[cmd(&["rm", "stream.txt"])]);
    test.cd("repro");
    test.run(&[cmd(&["lld-link", "@response.txt"])]);
    test.run(&[cmd(&["llvm-pdbutil", "export", "-stream=srcsrv", "-out=srcsrv.txt", "original.pdb"])]);
    assert_eq!(test.read("srcsrv.txt"), test.read("%p/Inputs/stream.txt"));
});

case!(missing_precompiled_debug_provider_warns, "COFF/precomp-link.test", &[], &[], |test| {
    test.run(&[cmd(&[
        "lld-link",
        "%S/Inputs/precomp-a.obj",
        "%S/Inputs/precomp-b.obj",
        "/nodefaultlib",
        "/entry:main",
        "/debug",
        "/pdb:%t.pdb",
        "/out:%t.exe",
        "/opt:ref",
        "/opt:icf",
    ])
    .error("%t.err")]);
    let warnings = test.read("%t.err");
    let warnings = String::from_utf8_lossy(&warnings);
    assert!(warnings.contains("LNK4099") && warnings.contains("precomp.obj"), "{warnings}");
    assert!(test.read("%t.exe").starts_with(b"MZ"));
});

case!(minimized_thinlto_bitcode_matches_full_index, "COFF/thinlto-object-suffix-replace.ll", &["x86"], &[], |test| {
    test.run(&[cmd(&["opt", "-thinlto-bc", "%s", "-thin-link-bitcode-file=%t.min.bc", "-o", "%t.obj"])]);
    test.run(&[cmd(&["lld-link", "/thinlto-index-only", "/entry:main", "%t.obj", "/out:%t.exe"])]);
    let full_index = test.read("%t.obj.thinlto.bc");
    test.run(&[cmd(&["rm", "%t.obj", "%t.obj.thinlto.bc"])]);
    test.run(&[cmd(&[
        "lld-link",
        "/thinlto-index-only",
        "/entry:main",
        "/thinlto-object-suffix-replace:.min.bc;.obj",
        "%t.min.bc",
        "/out:%t.exe",
    ])]);
    assert_eq!(test.read("%t.obj.thinlto.bc"), full_index);
});

case!(
    whole_archive_thinlto_members_have_distinct_identifiers,
    "COFF/thinlto-whole-archives.ll",
    &["x86"],
    &[],
    |test| {
        test.run(&[cmd(&["mkdir", "-p", "a", "b"])]);
        test.run(&[cmd(&["opt", "-thinlto-bc", "-o", "main.obj", "%s"])]);
        test.run(&[cmd(&["opt", "-thinlto-bc", "-o", "a/bar.obj", "%S/Inputs/lto-dep.ll"])]);
        test.run(&[cmd(&["opt", "-thinlto-bc", "-o", "b/bar.obj", "%S/Inputs/bar.ll"])]);
        test.run(&[cmd(&["llvm-ar", "crs", "a.lib", "a/bar.obj", "b/bar.obj"])]);
        test.run(&[cmd(&[
            "lld-link",
            "/out:main.exe",
            "/entry:main",
            "/wholearchive",
            "/lldsavetemps",
            "/subsystem:console",
            "main.obj",
            "a.lib",
        ])]);
        let resolutions = test.read("main.exe.resolution.txt");
        let resolutions = std::str::from_utf8(&resolutions).unwrap();
        let offsets: Vec<u64> =
            resolutions.lines().filter_map(|line| line.strip_prefix("a.libbar.obj")?.parse().ok()).collect();
        assert_eq!(offsets.len(), 2, "{resolutions}");
        assert_ne!(offsets[0], offsets[1]);
        assert!(test.read("main.exe").starts_with(b"MZ"));
    }
);
