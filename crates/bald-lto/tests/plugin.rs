#![cfg(all(target_os = "linux", feature = "lto"))]
use bald_lto::{InputFdPolicy, LtoPlugin};
use std::process::Command;

#[test]
fn independent_plugin_abi_descriptors_and_failure_cleanup() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("probe.c");
    std::fs::write(&source, include_str!("probe.c")).unwrap();
    let library = dir.path().join("probe.so");
    assert!(
        Command::new("cc")
            .args(["-shared", "-fPIC", "-Wall", "-Werror"])
            .arg(&source)
            .arg("-o")
            .arg(&library)
            .status()
            .unwrap()
            .success()
    );
    let bytes = b"BC\xc0\xdearbitrary mapped member bytes";
    let fd_count = || std::fs::read_dir("/proc/self/fd").unwrap().count();
    // glibc unloads this probe on the last close. musl may keep it resident.
    #[cfg(target_env = "gnu")]
    let resident = || {
        let name = std::ffi::CString::new(library.as_os_str().as_encoded_bytes()).unwrap();
        bald_dynamic_library::library::PluginLibrary::is_resident(&name)
    };
    let before = fd_count();
    for mode in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0] {
        let options = vec![format!("mode={mode}"), "generated.o".to_owned()];
        let result = LtoPlugin::load(
            library.to_str().unwrap(),
            &options,
            "out",
            bald_lto_abi::OutputKind::Relocatable,
            InputFdPolicy::RetainThroughFinish,
            &[],
            None,
        );
        if mode == 5 {
            assert!(result.is_err());
            #[cfg(target_env = "gnu")]
            assert!(!resident());
            continue;
        }
        let mut plugin = result.unwrap();
        if mode == 11 {
            #[cfg(target_env = "gnu")]
            assert!(resident());
            assert!(plugin.cleanup().unwrap_err().to_string().contains("cleanup failed (3)"));
            #[cfg(target_env = "gnu")]
            assert!(!resident());
            // A failed cleanup still closed the image and cleared the hooks.
            plugin.cleanup().unwrap();
            assert_eq!(fd_count(), before);
            continue;
        }
        if mode == 10 {
            let failure = plugin.claim("a.o", bytes).unwrap_err();
            assert!(failure.to_string().contains("failed during claim"));
            assert!(plugin.claim("b.o", bytes).unwrap().is_none());
            plugin.cleanup().unwrap();
            drop(plugin);
            assert_eq!(fd_count(), before);
            continue;
        }
        let mut resolutions = Vec::new();
        if matches!(mode, 7 | 8) {
            let handle = plugin.claim_with_used("archive.a(member0.o)", bytes, false).unwrap().unwrap();
            assert!(plugin.take_symbols(handle).is_empty());
        }
        for i in 0..if mode == 8 { 0 } else { 200 } {
            let claim = plugin.claim(&format!("archive.a(member{i}.o)"), bytes);
            if mode == 2 {
                assert!(claim.is_err());
                break;
            }
            if mode == 1 {
                assert!(claim.unwrap().is_none());
                continue;
            }
            let handle = claim.unwrap().unwrap();
            assert_eq!(plugin.take_symbols(handle)[0].name, b"probe");
            if mode != 6 || i != 199 {
                resolutions.push((handle, vec![2]));
            }
        }
        if mode != 1 && mode != 2 {
            let result = plugin.finish(resolutions);
            if mode == 3 {
                assert!(result.is_err());
            } else if mode == 9 {
                assert!(matches!(result, Err(error) if error.to_string().contains("produced no object files")));
            } else {
                let added = result.unwrap();
                assert!(plugin.finish(Vec::new()).is_err());
                assert!(plugin.claim("late.o", bytes).is_err());
                if mode == 8 {
                    assert!(added.objects.is_empty());
                } else {
                    assert_eq!(added.objects, [std::path::PathBuf::from("generated.o")]);
                }
                if mode == 4 {
                    assert_eq!(added.libraries, ["first", "second", "first"]);
                    assert_eq!(added.library_paths, [std::path::PathBuf::from("/probe/lib")]);
                }
            }
        }
        plugin.cleanup().unwrap();
        drop(plugin);
        assert_eq!(fd_count(), before);
    }
}
