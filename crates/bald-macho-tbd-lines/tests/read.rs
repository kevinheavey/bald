use bald_macho_tbd_lines::{Keep, Stub, Want, read};

struct All;
impl Keep for All {
    fn keep(&self, _: &[u8]) -> bool {
        true
    }
    fn runtime(&self) -> bool {
        true
    }
}

fn stub(text: &str, platform: &str) -> Result<Stub, usize> {
    read(text, &Want { cpu: "arm64", platform, implicit: false }, &All)
}

fn names(names: &[Vec<u8>]) -> Vec<&str> {
    names.iter().map(|name| std::str::from_utf8(name).unwrap()).collect()
}

const FOUR: &str = "--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64-macos, arm64e-macos ]
flags:           [ not_app_extension_safe ]
install-name:    '/usr/lib/liba.dylib'
current-version: 12.3
parent-umbrella:
  - targets:         [ x86_64-macos ]
    umbrella:        Other
  - targets:         [ arm64-macos ]
    umbrella:        Whole
allowable-clients:
  - targets:         [ x86_64-macos ]
    clients:         [ one, 'two' ]
reexported-libraries:
  - targets:         [ arm64-macos ]
    libraries:       [ '/usr/lib/libb.dylib' ]
exports:
  - targets:         [ x86_64-macos ]
    symbols:         [ _other ]
  - targets:         [ arm64-macos ]
    symbols:         [ _a, '_b,]',
                       _c ]
    objc-classes:    [ NSA ]
    objc-eh-types:   [ E ]
    objc-ivars:      [ NSA._x ]
    weak-symbols:    [ __Zw ]
    thread-local-symbols: [ _t ]
--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos ]
install-name:    '/usr/lib/libx.dylib'
exports:
  - symbols:         [ _x ]
--- !tapi-tbd
tbd-version:     4
targets:         [ arm64-macos ]
install-name:    '/usr/lib/libb.dylib'
exports:
  - symbols:         [ _d ]
...
";

#[test]
fn reads_what_is_for_the_target() {
    let stub = stub(FOUR, "macos").ok().unwrap();
    assert_eq!(
        names(&stub.lists.exports),
        ["_a", "_b,]", "_c", "_OBJC_CLASS_$_NSA", "_OBJC_METACLASS_$_NSA", "_OBJC_EHTYPE_$_E", "_OBJC_IVAR_$_NSA._x"]
            .into_iter()
            .chain(["__Zw", "_t", "_d"])
            .collect::<Vec<_>>()
    );
    assert_eq!(names(&stub.lists.weak_exports), ["__Zw"]);
    assert_eq!(names(&stub.lists.thread_local_exports), ["_t"]);
    assert_eq!(stub.lists.reexported, ["/usr/lib/libb.dylib"]);
    assert_eq!(stub.clients, ["one", "two"]);
    assert_eq!(stub.umbrella.as_deref(), Some("Whole"));
    let [first, second] = &stub.libraries[..] else { panic!("{} libraries", stub.libraries.len()) };
    assert_eq!((first.install_name.as_str(), first.current_version), ("/usr/lib/liba.dylib", 0xc_0300));
    assert_eq!((first.compatibility_version, first.clients, first.app_extension_unsafe), (0x1_0000, true, true));
    assert_eq!((second.install_name.as_str(), second.exports, second.reexported), ("/usr/lib/libb.dylib", 9, 1));
}

#[test]
fn older_stubs_have_one_platform() {
    let text = |tag: &str, platform: &str| {
        format!(
            "---{tag}\narchs: [ arm64, arm64e ]\nplatform: {platform}\ninstall-name: /a\nexports:\n  - archs: [ arm64 ]\n    \
             re-exports: [ /b ]\n    objc-classes: [ _A ]\n...\n"
        )
    };
    for (tag, class) in
        [("", "_OBJC_CLASS_$_A"), (" !tapi-tbd-v2", "_OBJC_CLASS_$_A"), (" !tapi-tbd-v3", "_OBJC_CLASS_$__A")]
    {
        for platform in ["macosx", "zippered"] {
            let stub = stub(&text(tag, platform), "macos").ok().unwrap();
            assert_eq!(names(&stub.lists.exports)[0], class);
            assert_eq!(stub.lists.reexported, ["/b"]);
        }
        assert_eq!(stub(&text(tag, "ios"), "macos").err(), Some(0));
    }
}

/// The targets come before the name that says that the library serves every platform.
#[test]
fn some_libraries_serve_every_platform() {
    for (name, serves) in [("/usr/lib/system/libsystem_kernel.dylib", true), ("/usr/lib/libz.dylib", false)] {
        let text = format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: {name}\nexports:\n  \
             - targets: [ arm64-macos ]\n    symbols: [ _a ]\n...\n"
        );
        assert_eq!(stub(&text, "driverkit").map(|stub| stub.lists.exports.len()).ok(), serves.then_some(1), "{name}");
    }
}

#[test]
fn gives_up_at_the_line_of_anything_unusual() {
    for (from, to) in [
        ("tbd-version:     4", "tbd-version:     5"),
        ("flags:           [ not_app_extension_safe ]", "flags:"),
        ("flags:           [ not_app_extension_safe ]", "flags: [ { a: b } ]"),
        ("current-version: 12.3", "current-version: 12.x"),
        ("current-version: 12.3", "current-version: '12.3"),
        ("current-version: 12.3", "current-version: '12''3'"),
        ("current-version: 12.3", "current-version: &a 12.3"),
        ("current-version: 12.3", "nothing-version: 12.3"),
        ("current-version: 12.3", "targets: [ arm64-macos ]"),
        ("    symbols:         [ _other ]", "   symbols: [ _other ]"),
        ("    symbols:         [ _other ]", "    symbols: [ _other"),
        ("    symbols:         [ _other ]", "    symbols: [ _other ] _x"),
        ("    symbols:         [ _other ]", "    symbols: [ _other\n      _x ]"),
        ("    symbols:         [ _other ]", "    symbols:\n      - _other"),
        ("    symbols:         [ _other ]", "    classes: [ _other ]"),
        ("    umbrella:        Other", "    umbrella: \"O\\ther\""),
        ("    clients:         [ one, 'two' ]", "    targets: [ arm64-macos ]"),
    ] {
        let at = FOUR.find(from).unwrap();
        let text = FOUR.replacen(from, to, 1);
        let gave_up = stub(&text, "macos").err();
        assert_eq!(gave_up, Some(text[..at].rfind('\n').unwrap() + 1), "{to}");
    }
    for text in ["", "a: b\n", "--- !tapi-tbd\n", "--- !tapi-tbd-v9\n...\n", "--- !tapi-tbd\ntbd-version: 4\n...\n"] {
        assert!(stub(text, "macos").is_err() || text.is_empty(), "{text}");
    }
    assert_eq!(stub(&FOUR.replace("_other", "_other#"), "macos").err(), FOUR.find("_other").map(|at| at + 6));
}
