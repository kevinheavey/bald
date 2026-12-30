//! Check the backend contract locally without requiring a Visual Studio install.
#![cfg(unix)]
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

#[test]
fn explicit_profile_backend_gets_the_expanded_command_and_owns_the_image() {
    let dir = tempfile::tempdir().unwrap();
    let tool = dir.path().join("Microsoft LINK");
    fs::write(
        &tool,
        r#"#!/bin/sh
test -z "$LINK$_LINK_" || exit 2
printf '%s\n' "$@" > received
case "$*" in
*/USEPROFILE*) exit 1;;
esac
echo image > app.exe
"#,
    )
    .unwrap();
    fs::set_permissions(&tool, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |mode| {
        fs::write(
            dir.path().join("input.rsp"),
            format!(r#"/LTCG {mode} "/PGD:Training Data.PGD" /OUT:app.exe main.obj"#),
        )
        .unwrap();
        Command::new(env!("CARGO_BIN_EXE_bald-pe"))
            .current_dir(dir.path())
            .args(["--flavor", "lld-link"])
            .arg(format!("--msvc-ltcg={}", tool.display()))
            .arg("@input.rsp")
            .env("LINK", "/NOLOGO")
            .env("_LINK_", "/NOLOGO")
            .output()
            .unwrap()
    };
    let result = run("/GENPROFILE");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(
        fs::read_to_string(dir.path().join("received")).unwrap(),
        "/NOLOGO\n/LTCG\n/GENPROFILE\n/PGD:Training Data.PGD\n/OUT:app.exe\nmain.obj\n/NOLOGO\n"
    );
    assert_eq!(fs::read(dir.path().join("app.exe")).unwrap(), b"image\n");
    let failed = run("/USEPROFILE");
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("profile-guided MSVC link failed"));
}

#[test]
fn only_a_foreign_pgd_version_selects_the_opt_in_link() {
    let dir = tempfile::tempdir().unwrap();
    let tool = dir.path().join("Microsoft LINK");
    fs::write(&tool, "#!/bin/sh\nprintf '%s\\n' \"$@\" > received\n").unwrap();
    fs::set_permissions(&tool, fs::Permissions::from_mode(0o755)).unwrap();
    let db = dir.path().join("demo.pgd");
    let received = dir.path().join("received");
    for (signature, mode, handoff) in [
        (b"POGO,\0\0\0", "/useprofile", false),
        (b"XOGO-\0\0\0", "/useprofile", false),
        (b"POGO-\0\0\0", "/genprofile", false),
        (b"POGO-\0\0\0", "/useprofile", true),
    ] {
        let mut streams = vec![Vec::new(); 7];
        streams[6] = vec![0; 288];
        streams[6][..8].copy_from_slice(signature);
        let data = bald_test_support_par::par(|par| {
            bald_pdb_msf_file::write::build_msf_with_block_size(par, &streams, 512).unwrap()
        });
        fs::write(&db, &data).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_bald-pe"))
            .current_dir(dir.path())
            .args(["--flavor", "lld-link", "/ltcg", mode, "/out:demo.exe", "missing.obj"])
            .arg(format!("--msvc-ltcg=pgd-fallback:{}", tool.display()))
            .env_remove("LINK")
            .env_remove("_LINK_")
            .output()
            .unwrap();
        assert_eq!(result.status.success(), handoff, "{result:?}");
        assert_eq!(received.exists(), handoff);
        assert_eq!(fs::read(&db).unwrap(), data);
    }
    assert_eq!(fs::read_to_string(received).unwrap(), "/ltcg\n/useprofile\n/out:demo.exe\nmissing.obj\n");
}

/// The early ARM64EC CRT has anti-dependencies from a guest name
/// to its decorated name and then to the exit stub that needs the guest.
/// Only the collected stub's own reference can be ignored.
#[test]
fn arm64ec_discarding_an_exit_stub_does_not_define_the_guest() {
    let dir = tempfile::tempdir().unwrap();
    let mut obj = vec![0u8; 60 + 8 + 10 + 7 * 18];
    let put = |buf: &mut [u8], at: usize, n: u32| buf[at..at + 4].copy_from_slice(&n.to_le_bytes());
    put(&mut obj, 0, 0x0001_a641);
    put(&mut obj, 8, 78);
    put(&mut obj, 12, 7);
    obj[20..27].copy_from_slice(b".wowthk");
    for (offset, value) in [(36, 8), (40, 60), (44, 68), (52, 1), (56, 0x60301020), (72, 5), (76, 14)] {
        put(&mut obj, offset, value);
    }
    let records = &mut obj[78..];
    for (index, name, section, class, aux) in
        [(0, b".wowthk".as_slice(), 1, 3, 1), (2, b"", 1, 2, 0), (3, b"#callee", 0, 105, 1), (5, b"callee", 0, 105, 1)]
    {
        let symbol = &mut records[index * 18..];
        symbol[..name.len()].copy_from_slice(name);
        symbol[12] = section;
        if class != 3 {
            symbol[14] = 32;
        }
        symbol[16] = class;
        symbol[17] = aux;
    }
    // Section definition, pick-any COMDAT. Relocate the guest address.
    put(records, 18, 8);
    records[22] = 1;
    records[30] = 1;
    records[32] = 2;
    put(records, 2 * 18 + 4, 4);
    for (aux, target) in [(4, 2), (6, 3)] {
        put(records, aux * 18, target);
        put(records, aux * 18 + 4, 4);
    }
    let name = b"#callee$exit_thunk\0";
    obj.extend_from_slice(&(4 + name.len() as u32).to_le_bytes());
    obj.extend_from_slice(name);
    fs::write(dir.path().join("ec.obj"), obj).unwrap();
    for root in ["", "/include:callee", "/include:#callee$exit_thunk"] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_bald-pe"));
        cmd.current_dir(dir.path()).env_remove("LINK").env_remove("_LINK_").args([
            "--flavor",
            "lld-link",
            "/machine:arm64ec",
            "/dll",
            "/noentry",
            "/opt:ref",
            "/out:ec.dll",
            "ec.obj",
        ]);
        if !root.is_empty() {
            cmd.arg(root);
        }
        let output = cmd.output().unwrap();
        assert_eq!(output.status.success(), root.is_empty(), "{output:?}");
        if !root.is_empty() {
            assert!(String::from_utf8_lossy(&output.stderr).contains("undefined symbol `callee`"));
        }
    }
}
