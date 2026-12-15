#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_invocation::{Error, capture_with};
use std::ffi::OsString;
use std::io;
use std::path::Path;

fn args(words: &str) -> Vec<OsString> {
    words.split_whitespace().map(OsString::from).collect()
}

#[test]
fn late_root_applies_to_all_inputs_and_outputs_after_response_expansion() {
    let cwd = Path::new("/work");
    let argv = args("ld.lld --chroot=decoy @rsp --chroot image");
    let mut reads = Vec::new();
    let cmd = capture_with(cwd, &argv, |p| {
        reads.push(p.to_owned());
        match p.to_str().unwrap() {
            "/work/rsp" => Ok(b"@/outside.rsp --dynamic-linker /lib/ld.so -o /bin/app".to_vec()),
            "/outside.rsp" => Ok(b"/../../obj/./unused/../first.o local.o -L/bad -L/lib -lx".to_vec()),
            "/work/image/bad/libx.so" | "/work/image/bad/libx.a" => Err(io::ErrorKind::NotFound.into()),
            "/work/image/lib/libx.so" => Ok(b"GROUP ( /lib/x.so AS_NEEDED ( companion.so ) )".to_vec()),
            "/work/image/obj/first.o" | "/work/local.o" | "/work/image/lib/x.so" | "/work/image/lib/companion.so" => {
                Ok(b"\x7fELF".to_vec())
            }
            _ => panic!("unexpected lookup {p:?}"),
        }
    })
    .unwrap();
    assert_eq!(cmd.inputs.len(), 4);
    assert_eq!(cmd.responses[1].0, Path::new("/outside.rsp"));
    assert_eq!(cmd.inputs[0].path, Path::new("/work/image/obj/first.o"));
    assert_eq!(cmd.inputs[1].path, Path::new("/work/local.o"));
    assert_eq!(cmd.scripts[0].file.missing, reads[4..6]);
    assert_eq!(cmd.scripts[0].inputs, 2..4);
    assert!(cmd.inputs[3].state.as_needed);
    assert_eq!(cmd.interpreter.as_deref(), Some("/lib/ld.so"));
    assert_eq!(cmd.output, Path::new("/work/image/bin/app"));
    assert_eq!(cmd.directories, ["/work/image/bad", "/work/image/lib"].map(Path::new));
}

#[test]
fn script_sysroot_is_distinct_from_the_replay_root() {
    for driver in ["ld.bfd", "ld.lld"] {
        let cmd = capture_with(
            Path::new("/work"),
            &args(&format!("{driver} --chroot=/tree --sysroot=/sdk -L=/lib -lx /local.ld -o ../out")),
            |p| match p.to_str().unwrap() {
                "/tree/sdk/lib/libx.so" | "/tree/local.ld" => Ok(b"INPUT(/a.o =/b.o)".to_vec()),
                "/tree/sdk/a.o" | "/tree/sdk/b.o" | "/tree/a.o" => Ok(b"\x7fELF".to_vec()),
                _ => panic!("unexpected lookup {p:?}"),
            },
        )
        .unwrap();
        assert_eq!(cmd.output, Path::new("/work/../out"));
        assert_eq!(
            cmd.inputs.iter().map(|i| i.path.as_path()).collect::<Vec<_>>(),
            ["/tree/sdk/a.o", "/tree/sdk/b.o", "/tree/a.o", "/tree/sdk/b.o"].map(Path::new)
        );
    }
}

#[test]
fn lld_requires_a_named_sysroot_ancestor_for_implicit_rebasing() {
    for (script, input) in [("lib/x.ld", "/a.o"), ("./lib/x.ld", "/work/a.o"), ("/work/lib/x.ld", "/work/a.o")] {
        let cmd = capture_with(Path::new("/work"), &args(&format!("ld.lld --sysroot=. {script}")), |p| {
            if p == Path::new("/work/lib/x.ld") {
                Ok(b"INPUT(/a.o)".to_vec())
            } else {
                assert_eq!(p, Path::new(input));
                Ok(b"\x7fELF".to_vec())
            }
        })
        .unwrap();
        assert_eq!(cmd.inputs[0].path, Path::new(input));
    }
}

#[test]
fn relative_script_sysroot_with_conflicting_root_and_plugin_paths_fail_closed() {
    let read = |_: &Path| Ok(b"INPUT(/a.o)".to_vec());
    for command in [
        "ld.lld --chroot root --sysroot=. ./root/lib/x.ld",
        "ld.bfd -plugin /tool/liblto_plugin.so -plugin-opt=/tool/lto-wrapper -plugin-opt=-fresolution=/tmp/f --chroot root x.o",
    ] {
        assert!(matches!(capture_with(Path::new("/work"), &args(command), read), Err(Error::Unsupported(_))));
    }
}

#[test]
fn version_script_uses_the_last_root_and_empty_root_cancels() {
    for (option, expected) in [("-chroot=root", "/work/root"), ("--chroot=", "/")] {
        let cmd = capture_with(
            Path::new("/work"),
            &args(&format!("ld.lld --chroot=/old --shared --version-script=/versions /x.o {option}")),
            |_| Ok(b"\x7fELF".to_vec()),
        )
        .unwrap();
        assert_eq!(cmd.version_script.unwrap().0, Path::new(expected).join("versions"));
        assert_eq!(cmd.inputs[0].path, Path::new(expected).join("x.o"));
    }
}

#[test]
fn runtime_paths_follow_driver_and_tag_policy_without_filesystem_lookups() {
    let cwd = Path::new("/work");
    let read = |p: &Path| {
        let mut bytes = b"\x7fELF".to_vec();
        bytes.resize(18, 0);
        bytes[16] = if p.ends_with("libx.so") { 3 } else { 1 };
        Ok(bytes)
    };
    for (driver, expected) in [("ld.bfd", "$ORIGIN:/lib:/local"), ("ld.lld", "$ORIGIN:/lib:/lib:/local:$ORIGIN")] {
        let argv = args(&format!(
            "{driver} --chroot image --disable-new-dtags --rpath=$ORIGIN:/lib -rpath /lib --enable-new-dtags --rpath /local -rpath=$ORIGIN /lib/libx.so"
        ));
        let cmd = capture_with(cwd, &argv, |p| {
            assert_eq!(p, Path::new("/work/image/lib/libx.so"));
            read(p)
        })
        .unwrap();
        assert_eq!(cmd.rpath.as_deref(), Some(expected));
        assert!(!cmd.legacy_rpath);
    }
    for command in [
        "ld.bfd -rpath a -static entry.o",
        "ld.bfd --rpath-link=/etc libx.so",
        "ld.bfd -rpath-link dep libx.so",
        "ld.lld libx.so -rpath-link",
        "ld.lld libx.so --rpath-link -rpath /lib",
        "ld.bfd -rpath a -rpath a:b libx.so",
        "ld.lld -rpath= libx.so",
        "ld.bfd -rpath=a::b libx.so",
    ] {
        assert!(matches!(capture_with(cwd, &args(command), read), Err(Error::Unsupported(_))));
    }
}

#[test]
fn lld_rpath_link_neither_searches_nor_changes_the_literal_runpath() {
    for option in ["-rpath-link dep", "--rpath-link dep", "-rpath-link=dep", "--rpath-link=dep"] {
        let argv = args("ld.lld @rsp");
        let cmd = capture_with(Path::new("/work"), &argv, |p| match p.to_str().unwrap() {
            "/work/rsp" => Ok(format!("{option} -Llib -lx -rpath $ORIGIN/../lib:").into_bytes()),
            "/work/lib/libx.so" => {
                let mut bytes = vec![0; 18];
                bytes[..4].copy_from_slice(b"\x7fELF");
                bytes[16] = 3;
                Ok(bytes)
            }
            _ => panic!("unexpected lookup {p:?}"),
        })
        .unwrap();
        assert_eq!(cmd.directories, [Path::new("/work/lib")]);
        assert_eq!(cmd.rpath.as_deref(), Some("$ORIGIN/../lib:"));
    }
}
