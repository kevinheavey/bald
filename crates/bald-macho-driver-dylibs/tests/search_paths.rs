use bald_macho_driver_paths::Search;
use bald_macho_dylib_search::{find_reexport_fallback, find_reexport_search};
use bald_macho_types::CPU_TYPE_X86_64;
use std::path::{Path, PathBuf};

#[test]
fn basename_search_keeps_directory_order_and_framework_versions() {
    let search = Search {
        missing: None,
        syslibroot: &[],
        dylibs_first: true,
        archives_only: false,
        no_defaults: true,
        print: false,
    };
    let libraries = [PathBuf::from("one"), PathBuf::from("two")];
    let found = find_reexport_search("/missing/libC.dylib", &libraries, &[], &search, |p| {
        p == Path::new("one/libC.dylib") || p == Path::new("two/libC.tbd")
    });
    assert_eq!(found, Some(PathBuf::from("one/libC.dylib")));
    let found = find_reexport_search("/opt/Foo.framework/Versions/A/Foo", &[], &libraries, &search, |p| {
        p == Path::new("two/Foo.framework/Versions/A/Foo.tbd")
    });
    assert_eq!(found, Some(PathBuf::from("two/Foo.framework/Versions/A/Foo.tbd")));
}

/// As ld64: a re-exported framework is also found by its top-level stub,
/// and a library inside a framework is never taken from -L.
#[test]
fn framework_reexports_follow_ld64_search() {
    let search = Search {
        missing: None,
        syslibroot: &[],
        dylibs_first: true,
        archives_only: false,
        no_defaults: true,
        print: false,
    };
    let dirs = [PathBuf::from("fw")];
    let found = find_reexport_search("/Library/Frameworks/Sub.framework/Versions/A/Sub", &[], &dirs, &search, |p| {
        p == Path::new("fw/Sub.framework/Sub.tbd")
    });
    assert_eq!(found, Some(PathBuf::from("fw/Sub.framework/Sub.tbd")));
    let install = "/System/Library/Frameworks/OpenGL.framework/Versions/A/Libraries/libGL.dylib";
    let found = find_reexport_search(install, &[PathBuf::from("x11")], &[], &search, |p| {
        p == Path::new("x11/libGL.tbd") || p == Path::new("x11/libGL.dylib")
    });
    assert_eq!(found, None);
}

#[test]
fn stub_rpaths_filter_targets_and_expand_loader_path() {
    let stub = br#"{"tapi_tbd_version":5,"main_library":{"rpaths":[{"targets":["arm64-macos"],"paths":["bad"]},{"targets":[],"paths":["empty"]},{"targets":["x86_64-macos"],"paths":["@loader_path/deps"]}]}}"#;
    for target in ["x86_64-macos", "arm64-macos", "x86_64-ios"] {
        let found = find_reexport_fallback(
            &[],
            "@rpath/libB.dylib",
            (Path::new("stubs/libA.tbd"), stub, CPU_TYPE_X86_64, None),
            None,
            &[],
            Some(target),
            |p| p == Path::new("stubs/deps/libB.dylib"),
        );
        assert_eq!(found.is_some(), target == "x86_64-macos");
    }
}

#[test]
fn sdk_roots_and_default_frameworks_keep_driver_order() {
    let roots = [PathBuf::from("first"), PathBuf::from("second")];
    let search = Search {
        missing: None,
        syslibroot: &roots,
        dylibs_first: false,
        archives_only: false,
        no_defaults: false,
        print: false,
    };
    let dirs = search.dirs(&[PathBuf::from("/opt/libs")], ["Library/Frameworks", "System/Library/Frameworks"]);
    assert_eq!(
        dirs,
        [
            "first/opt/libs",
            "second/opt/libs",
            "/opt/libs",
            "first/Library/Frameworks",
            "second/Library/Frameworks",
            "first/System/Library/Frameworks",
            "second/System/Library/Frameworks"
        ]
        .map(PathBuf::from)
    );
    let found = bald_macho_dylib_search::tbd_for_install_name(&roots, "/usr/lib/libA.dylib", |p| {
        p == Path::new("first/usr/lib/libA.tbd")
    });
    assert_eq!(found, Some(PathBuf::from("first/usr/lib/libA.tbd")));
}

#[test]
fn an_sdk_directory_hides_the_literal_one() {
    let sdk = std::env::temp_dir().join(format!("bald-macho-sdk-{}", std::process::id()));
    let shadowed = PathBuf::from("/bald-shadowed/lib");
    std::fs::create_dir_all(sdk.join("bald-shadowed/lib")).unwrap();
    let roots = [sdk.clone()];
    let search = Search {
        missing: None,
        syslibroot: &roots,
        dylibs_first: false,
        archives_only: false,
        no_defaults: true,
        print: false,
    };
    let dirs = search.dirs(&[shadowed, PathBuf::from("/bald-absent/lib")], ["usr/lib", "usr/local/lib"]);
    std::fs::remove_dir_all(&sdk).unwrap();
    assert_eq!(dirs, [sdk.join("bald-shadowed/lib"), sdk.join("bald-absent/lib"), PathBuf::from("/bald-absent/lib")]);
}
