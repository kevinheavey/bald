use std::fs;

use super::{executable, python, successful, workspace};

const RECORD_LINK: &str = r#"#!/bin/sh
set -eu
printf '%s\0' "$@" >> "$CALL_LOG"
printf '\0' >> "$CALL_LOG"
while [ "$1" != -o ]; do shift; done
printf object > "$2"
"#;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn partial_driver_forwards_lto_options_to_both_links() {
    for joined in [false, true] {
        let temporary = tempfile::Builder::new().prefix("partial driver ").tempdir().unwrap();
        let root = temporary.path();
        let log = root.join("calls");
        let linker = root.join("linker");
        executable(&linker, RECORD_LINK);
        let object = root.join("input.o");
        fs::write(&object, b"object").unwrap();
        let backend = root.join("LLVM backend");
        let mut options = if joined {
            vec![format!("--lto-backend={}", backend.display()), "--thinlto-jobs=2".into()]
        } else {
            vec!["--lto-backend".into(), backend.to_str().unwrap().into(), "--thinlto-jobs".into(), "2".into()]
        };
        options.push("--verbose".into());
        let exports = ["--export=__heap_base", "--export", "__data_end"];
        let codegen =
            ["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh=false", "-mllvm", "-exception-model=wasm"];
        successful(
            python()
                .arg(workspace().join("scripts/wasm-partial-driver.py"))
                .args(["-flavor", "wasm"])
                .args(&options)
                .args(codegen)
                .args(exports)
                .arg(&object)
                .arg("-o")
                .arg(root.join("out.wasm"))
                .env("BALD_REAL_LINKER", &linker)
                .env("CALL_LOG", &log),
        );
        let recorded = fs::read_to_string(log).unwrap();
        let calls: Vec<Vec<_>> =
            recorded.strip_suffix("\0\0").unwrap().split("\0\0").map(|stage| stage.split('\0').collect()).collect();
        let [partial, final_link] = calls.as_slice() else { panic!("{calls:?}") };
        assert!(partial.contains(&"-r") && !final_link.contains(&"-r"), "{calls:?}");
        let input = object.to_str().unwrap();
        assert!(partial.contains(&input) && !final_link.contains(&input), "{calls:?}");
        assert!(partial.contains(&"--export-if-defined=__heap_base"));
        assert!(partial.contains(&"--export-if-defined=__data_end"));
        assert!(final_link.windows(exports.len()).any(|args| args == exports));
        for call in calls {
            assert_eq!(&call[..2], ["-flavor", "wasm"]);
            assert!(!call[2..].contains(&"-flavor"));
            assert!(options.iter().all(|option| call.contains(&option.as_str())), "{call:?}");
            assert!(call.windows(codegen.len()).any(|args| args == codegen), "{call:?}");
        }
    }
}

#[test]
#[ignore = "requires managed Python"]
fn partial_driver_defers_synthetic_constructor_export() {
    for export in [vec!["--export=__wasm_call_ctors"], vec!["--export", "__wasm_call_ctors"]] {
        let temporary = tempfile::tempdir().unwrap();
        let root = temporary.path();
        let log = root.join("calls");
        let linker = root.join("linker");
        executable(&linker, RECORD_LINK);
        let source = root.join("input.o");
        fs::write(&source, b"\0asm\x01\0\0\0").unwrap();
        let output = root.join("out.wasm");
        let flags = ["--export=user_root", "--no-stack-first", "--global-base=1024"];
        successful(
            python()
                .arg(workspace().join("scripts/wasm-partial-driver.py"))
                .arg(&source)
                .args(&export)
                .args(flags)
                .arg("-o")
                .arg(&output)
                .env("BALD_REAL_LINKER", &linker)
                .env("CALL_LOG", &log),
        );
        let recorded = fs::read_to_string(log).unwrap();
        let calls: Vec<Vec<_>> =
            recorded.strip_suffix("\0\0").unwrap().split("\0\0").map(|stage| stage.split('\0').collect()).collect();
        let [partial, final_link] = calls.as_slice() else { panic!("{calls:?}") };
        for flag in ["-r", "--export-if-defined=__wasm_call_ctors", "--export=user_root"] {
            assert!(partial.contains(&flag), "{partial:?}");
        }
        for flag in ["__wasm_call_ctors", "--export=__wasm_call_ctors", "--no-stack-first", "--global-base=1024"] {
            assert!(!partial.contains(&flag), "{partial:?}");
        }
        assert_eq!(&final_link[..2], ["-flavor", "wasm"]);
        let expected: Vec<_> = export.into_iter().chain(flags).chain(["-o", output.to_str().unwrap()]).collect();
        assert_eq!(&final_link[2..final_link.len() - 1], expected);
    }
}
