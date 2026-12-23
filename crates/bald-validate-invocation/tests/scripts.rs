#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_invocation::{Error, State, lookups};
use std::ffi::OsString;
use std::io;
use std::path::Path;
use std::sync::Arc;

fn args(words: &str) -> Vec<OsString> {
    words.split_whitespace().map(OsString::from).collect()
}

fn missing() -> io::Error {
    io::ErrorKind::NotFound.into()
}

#[test]
fn libc_group_in_a_sysroot_records_the_script_and_every_member() {
    // Shape of the installed glibc script. No host files are required.
    let script = br#"/* GNU ld script
    Use the shared library, but some functions are only in the static library. */
    OUTPUT_FORMAT(elf64-x86-64)
    GROUP ( /lib/libc.so.6 /usr/lib/libc_nonshared.a AS_NEEDED ( /lib64/ld-linux-x86-64.so.2 ) )
    "#;
    for driver in ["ld.bfd", "ld.lld"] {
        let argv = args(&format!("{driver} --sysroot=/sdk -L=/first -L=/usr/lib -lc"));
        let mut observed = Vec::new();
        let cmd = lookups(Path::new("/work"), &argv, |p| {
            observed.push(p.to_owned());
            match p.to_str().unwrap() {
                "/sdk/usr/lib/libc.so" => Ok(script.to_vec()),
                "/sdk/usr/lib/libc_nonshared.a" => Ok(b"!<arch>\n".to_vec()),
                "/sdk/lib/libc.so.6" | "/sdk/lib64/ld-linux-x86-64.so.2" => Ok(b"\x7fELF".to_vec()),
                _ => Err(missing()),
            }
        })
        .unwrap();
        assert_eq!(
            observed,
            [
                "/sdk/first/libc.so",
                "/sdk/first/libc.a",
                "/sdk/usr/lib/libc.so",
                "/sdk/lib/libc.so.6",
                "/sdk/usr/lib/libc_nonshared.a",
                "/sdk/lib64/ld-linux-x86-64.so.2"
            ]
            .map(Path::new)
        );
        let [record] = cmd.scripts.as_slice() else { panic!() };
        assert_eq!(record.inputs, 0..3);
        assert_eq!(record.file.path, observed[2]);
        assert_eq!(record.file.bytes.as_ref(), script);
        assert_eq!(record.file.missing, observed[..2]);
        let group = cmd.inputs[0].group;
        assert!(group.is_some());
        for (i, input) in cmd.inputs.iter().enumerate() {
            assert_eq!(input.path, observed[i + 3]);
            assert_eq!(input.group, group);
        }
    }
}

#[test]
fn nested_inputs_inherit_state_without_leaking_it_to_siblings() {
    let cwd = Path::new("/work");
    let argv = args(
        "ld.bfd --push-state -static --whole-archive -L/first -L/lib -lwrap -lwrap --pop-state --start-group last.o --end-group",
    );
    let cmd = lookups(cwd, &argv, |p| match p.to_str().unwrap() {
        "/lib/libwrap.a" => {
            Ok(b"GROUP( nested.ld AS_NEEDED( helper.ld -lspecial ) after.o ); INPUT(finish.o)".to_vec())
        }
        "/lib/nested.ld" => Ok(b"INPUT (local.o)".to_vec()),
        "/lib/helper.ld" => Ok(b"# dependencies\nINPUT (needed.o)".to_vec()),
        "/first/libspecial.a" => Ok(b"!<arch>\n".to_vec()),
        "/lib/local.o" | "/lib/needed.o" | "/lib/after.o" | "/lib/finish.o" | "/work/last.o" => Ok(b"\x7fELF".to_vec()),
        _ => Err(missing()),
    })
    .unwrap();
    assert_eq!(cmd.inputs.len(), 11);
    assert_eq!(cmd.scripts.iter().map(|s| s.inputs.clone()).collect::<Vec<_>>(), [0..5, 0..1, 1..2, 5..10, 5..6, 6..7]);
    assert!(Arc::ptr_eq(&cmd.scripts[0].file.bytes, &cmd.scripts[3].file.bytes));
    assert_ne!(cmd.inputs[0].group, cmd.inputs[5].group);
    assert_ne!(cmd.inputs[0].group, cmd.inputs[10].group);
    for chunk in [&cmd.inputs[..5], &cmd.inputs[5..10]] {
        assert!(chunk[0].group.is_some());
        for (i, file) in chunk.iter().enumerate() {
            assert_eq!(file.state, State { static_only: true, whole_archive: true });
            assert_eq!(file.group, if i == 4 { None } else { chunk[0].group });
        }
    }
    assert_eq!(cmd.inputs[10].state, State::default());
}

#[test]
fn gcc_script_relative_name_and_dash_l_have_different_search_orders() {
    let argv = args("ld.lld /scripts/libgcc_s.so -L/first -L/lib");
    let cwd = Path::new("/work");
    let resolve = |early: Option<io::Result<Vec<u8>>>| {
        let mut early = early;
        lookups(cwd, &argv, |p| match p.to_str().unwrap() {
            "/scripts/libgcc_s.so" => Ok(b"GROUP ( libgcc_s.so.1 -lgcc )".to_vec()),
            "/scripts/libgcc_s.so.1" => early.take().unwrap_or_else(|| Err(missing())),
            "/lib/libgcc_s.so.1" | "/first/libgcc.a" => Ok(b"\x7fELF".to_vec()),
            "/scripts/libgcc.a" => panic!("-l must not implicitly search beside the script"),
            _ => Err(missing()),
        })
    };
    let no_local = resolve(None).unwrap();
    assert_eq!(
        no_local.inputs[0].missing,
        ["/scripts/libgcc_s.so.1", "/work/libgcc_s.so.1", "/first/libgcc_s.so.1"].map(Path::new)
    );
    assert_eq!(no_local.inputs[1].missing, [Path::new("/first/libgcc.so")]);
    let local = resolve(Some(Ok(b"\x7fELF".to_vec()))).unwrap();
    assert_eq!(local.inputs[0].path, Path::new("/scripts/libgcc_s.so.1"));
    assert!(local.inputs[0].missing.is_empty());
    assert!(matches!(resolve(Some(Err(io::Error::other("not recorded")))), Err(Error::Io(_))));
}

#[test]
fn absolute_paths_in_a_host_script_need_explicit_sysroot_markers() {
    for driver in ["ld.bfd", "ld.lld"] {
        let argv = args(&format!("{driver} --sysroot=/sdk /sdk-host/script.ld"));
        let cmd = lookups(Path::new("/work"), &argv, |p| match p.to_str().unwrap() {
            "/sdk-host/script.ld" => Ok(b"INPUT(/lib/a.o =/lib/b.o)".to_vec()),
            "/lib/a.o" | "/sdk/lib/b.o" => Ok(b"\x7fELF".to_vec()),
            _ => Err(missing()),
        })
        .unwrap();
        assert_eq!(cmd.inputs[0].path, Path::new("/lib/a.o"));
        assert_eq!(cmd.inputs[1].path, Path::new("/sdk/lib/b.o"));
    }
}

#[test]
fn a_nested_group_belongs_to_the_outer_one() {
    let argv = args("ld.bfd outer");
    let link = lookups(Path::new("/work"), &argv, |p| match p.to_str().unwrap() {
        "/work/outer" => Ok(b"GROUP(inner b.o)".to_vec()),
        "/work/inner" => Ok(b"GROUP(a.o)".to_vec()),
        "/work/a.o" | "/work/b.o" => Ok(b"\x7fELF".to_vec()),
        _ => Err(missing()),
    })
    .unwrap();
    assert_eq!(link.inputs.len(), 2);
    assert!(link.inputs[0].group.is_some() && link.inputs[0].group == link.inputs[1].group);
}

#[test]
fn reject_unknown_script_semantics_cycles_and_partial_lists() {
    let cwd = Path::new("/work");
    let argv = args("ld.bfd wrapper");
    for script in [
        "INPUT(a.o) PROVIDE(x = 0);",
        "INPUT(a.o) endless = 7",
        "SECTIONS { .text : { *(.text) } }",
        "OUTPUT_FORMAT(elf64-x86-64)",
        "INPUT(a.o) SEARCH_DIR(/extra)",
        "INPUT ()",
        "GROUP",
        "INPUT(AS_NEEDED())",
        "GROUP(AS_NEEDED(a.o)",
        "INPUT(a.o) /*",
        "GROUP(GROUP(a.o))",
        "INPUT(a.o -T)",
        "INPUT(wrapper)",
        "INPUT(other)",
        "INPUT(AS_NEEDED(AS_NEEDED(a.o)))",
    ] {
        let result = lookups(cwd, &argv, |p| match p.to_str().unwrap() {
            "/work/wrapper" => Ok(script.as_bytes().to_vec()),
            "/work/other" => Ok(b"INPUT(wrapper)".to_vec()),
            _ => Ok(b"\x7fELF".to_vec()),
        });
        assert!(matches!(result, Err(Error::Unsupported(_))), "{script}: {result:?}");
    }
}

#[test]
fn included_text_has_a_driver_specific_parent_and_preserves_state() {
    for (driver, expected) in [("ld.bfd", "/wrappers/leaf input.o"), ("ld.lld", "/aux/leaf input.o")] {
        let argv = args(&format!("{driver} -L/aux --whole-archive /wrappers/main.ld -lafter"));
        let cmd = lookups(Path::new("/work"), &argv, |path| match path.to_str().unwrap() {
            "/wrappers/main.ld" => Ok(b"SEARCH_DIR(/other); INCLUDE child.ld;".to_vec()),
            "/aux/child.ld" => Ok(br#"INPUT(AS_NEEDED("leaf input.o"))"#.to_vec()),
            "/wrappers/leaf input.o" | "/aux/leaf input.o" => Ok(b"\x7fELF".to_vec()),
            "/other/libafter.a" => Ok(b"!<arch>\n".to_vec()),
            _ => Err(missing()),
        })
        .unwrap();
        assert_eq!(cmd.inputs[0].path, Path::new(expected));
        assert!(cmd.inputs[0].state.whole_archive);
        assert_eq!(cmd.inputs[1].missing, ["/aux/libafter.so", "/aux/libafter.a", "/other/libafter.so"].map(Path::new));
        assert_eq!(cmd.scripts[1].file.missing, [Path::new("/work/child.ld")]);
    }
}

#[test]
fn includes_require_complete_non_recursive_scripts_and_unambiguous_search_state() {
    for (flags, outer, inner) in [
        ("", "INCLUDE sub.ld", "INCLUDE main.ld"),
        ("", "INCLUDE sub.ld", "SECTIONS { .text : { *(.text) } }"),
        ("", "INCLUDE sub.ld", "\x7fELF"),
        ("", "INPUT(a.o) INCLUDE sub.ld", "SEARCH_DIR(d) INPUT(b.o)"),
        ("", "INCLUDE \"unterminated", ""),
        ("-nostdlib", "SEARCH_DIR(d) INPUT(a.o)", ""),
        ("", "SEARCH_DIR(=/lib) INPUT(a.o)", ""),
    ] {
        let argv = args(&format!("ld.bfd {flags} main.ld"));
        let result = lookups(Path::new("/work"), &argv, |path| match path.to_str().unwrap() {
            "/work/main.ld" => Ok(outer.as_bytes().to_vec()),
            "/work/sub.ld" => Ok(inner.as_bytes().to_vec()),
            _ => Ok(b"\x7fELF".to_vec()),
        });
        assert!(matches!(result, Err(Error::Unsupported(_))), "{outer}: {result:?}");
    }
}

#[test]
fn assignments_and_assertions_name_no_files() {
    let argv = args("ld.bfd main.ld");
    let link = lookups(Path::new("/work"), &argv, |p| match p.to_str().unwrap() {
        "/work/main.ld" => Ok(b"EXTERN(a b) INPUT(a.o) INCLUDE bounds.ld".to_vec()),
        "/work/bounds.ld" => {
            Ok(b"stop = ADDR(.text) + SIZEOF(.text); ASSERT(SIZEOF(.text) == 0x20, \"INPUT(b.o)\")".to_vec())
        }
        "/work/a.o" => Ok(b"\x7fELF".to_vec()),
        _ => Err(missing()),
    })
    .unwrap();
    assert_eq!(link.inputs.len(), 1);
}

#[test]
fn a_layout_script_is_recorded_unless_it_could_name_files() {
    let find = |text: &str| {
        lookups(Path::new("/work"), &args("ld.lld -T layout a.o"), |p| match p.to_str().unwrap() {
            "/work/layout" => Ok(text.as_bytes().to_vec()),
            _ => Ok(b"\x7fELF".to_vec()),
        })
    };
    let link = find("SECTIONS { .text : { *(.text) } }").unwrap();
    assert_eq!((link.scripts.len(), link.inputs.len()), (1, 1));
    assert_eq!(link.scripts[0].file.path, Path::new("/work/layout"));
    for text in ["INCLUDE more.ld", "SECTIONS {} INPUT(b.o)", "GROUP(b.a)", "STARTUP(crt0.o)", "SEARCH_DIR(/lib)"] {
        assert!(matches!(find(text), Err(Error::Unsupported(_))), "{text}");
    }
}
