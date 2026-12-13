#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_invocation::{Error, State, capture_with, inventory_with};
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
        let cmd = capture_with(Path::new("/work"), &argv, |p| {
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
            assert_eq!(input.state.as_needed, i == 2);
        }
    }
}

#[test]
fn nested_inputs_inherit_state_without_leaking_it_to_siblings() {
    let cwd = Path::new("/work");
    let argv = args(
        "ld.bfd --push-state -static --whole-archive -L/first -L/lib -lwrap -lwrap --pop-state --start-group last.o --end-group",
    );
    let cmd = capture_with(cwd, &argv, |p| match p.to_str().unwrap() {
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
            assert_eq!(file.state, State { static_only: true, whole_archive: true, as_needed: matches!(i, 1 | 2) });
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
        capture_with(cwd, &argv, |p| match p.to_str().unwrap() {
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
        let cmd = capture_with(Path::new("/work"), &argv, |p| match p.to_str().unwrap() {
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
fn nested_rescan_structure_is_inventory_only() {
    let cwd = Path::new("/work");
    let argv = args("ld.bfd outer");
    let read = |p: &Path| match p.to_str().unwrap() {
        "/work/outer" => Ok(b"GROUP(inner b.o)".to_vec()),
        "/work/inner" => Ok(b"GROUP(a.o)".to_vec()),
        "/work/a.o" | "/work/b.o" => Ok(b"\x7fELF".to_vec()),
        _ => Err(missing()),
    };
    let inventory = inventory_with(cwd, &argv, read).unwrap();
    assert_eq!(inventory.inputs.len(), 2);
    assert_eq!(inventory.unchecked, ["nested script GROUP"]);
    assert!(matches!(capture_with(cwd, &argv, read), Err(Error::Unsupported(_))));
}

#[test]
fn reject_unknown_script_semantics_cycles_and_partial_lists() {
    let cwd = Path::new("/work");
    let argv = args("ld.bfd wrapper");
    for script in [
        "INPUT(a.o) PROVIDE(x = 0);",
        "INPUT(a.o) ignored = 7;",
        "SECTIONS { .text : { *(.text) } }",
        "OUTPUT_FORMAT(elf32-i386) INPUT(a.o)",
        "SEARCH_DIR(/extra) INPUT(a.o)",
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
        let result = capture_with(cwd, &argv, |p| match p.to_str().unwrap() {
            "/work/wrapper" => Ok(script.as_bytes().to_vec()),
            "/work/other" => Ok(b"INPUT(wrapper)".to_vec()),
            _ => Ok(b"\x7fELF".to_vec()),
        });
        assert!(matches!(result, Err(Error::Unsupported(_))), "{script}: {result:?}");
    }
}
