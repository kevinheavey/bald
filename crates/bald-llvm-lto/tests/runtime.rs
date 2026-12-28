//! Exercise actual LLVM identity and process-global state, not just version text.
use bald_llvm_lto::Session;
use bald_llvm_lto::native::NativeInput;
use bald_llvm_lto_bridge::Compiler;
use bald_llvm_lto_policy::last::Last;
use bald_llvm_lto_types::{CompileOptions, NativeSymbols};
use bald_test_support_lto::audit::Toolchain;
use std::path::Path;
use std::process::Command;

fn clang(clang: &Path, args: &[&str], source: &Path, output: &Path) {
    assert!(Command::new(clang).args(args).arg(source).arg("-o").arg(output).status().unwrap().success());
}

#[test]
fn shared_runtime_sessions_are_stable_and_mismatches_fail() {
    let Some(toolchain) = Toolchain::discover() else {
        return;
    };
    let library = toolchain.library;
    if std::env::var_os("BALD_TEST_CONFIGURED_RUNTIME_CHILD").is_some() {
        let options = ["-inline-threshold=7".to_owned()];
        let first = Session::open_with_options(&library, &options).unwrap();
        let second = Session::open_with_options(&library, &options).unwrap();
        assert_eq!(first.version(), second.version());
        drop((first, second));
        Session::open_with_options(&library, &options).unwrap();
        assert!(Session::open(&library).is_err());
        return;
    }
    assert!(
        Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "shared_runtime_sessions_are_stable_and_mismatches_fail",])
            .env("BALD_TEST_CONFIGURED_RUNTIME_CHILD", "1")
            .status()
            .unwrap()
            .success()
    );
    let adapter = toolchain.helper;
    let clang_path = toolchain.clang;
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("answer.c");
    let bitcode = temp.path().join("answer.bc");
    std::fs::write(&source, "int answer(void) { return 42; }").unwrap();
    clang(&clang_path, &["--target=x86_64-pc-windows-msvc", "-flto=thin", "-c"], &source, &bitcode);
    {
        let session = Session::open(&library).unwrap();
        Compiler::open(&adapter, session.runtime()).unwrap();
        let same = Session::open_with_options(&library, &["-O3".into()]).unwrap();
        assert_eq!(session.version(), same.version());
        for option in ["-O", "-O4", "-O=4", "-O-1", "-Obad", "--O4"] {
            let error = Session::open_with_options(&library, &[option.into()])
                .err()
                .expect("invalid optimization options must fail");
            assert!(error.to_string().contains("expected -O0, -O1, -O2 or -O3"), "{option}: {error:#}");
        }
        let error = Session::open_with_options(&library, &["-inline-threshold=7".into()])
            .err()
            .expect("conflicting options must fail");
        assert!(error.to_string().contains("already configured"), "{error:#}");
        // A same-version library with its own static identity is not the runtime.
        if cfg!(unix) {
            let fake = temp.path().join("fake.c");
            let shared = temp.path().join("fake.so");
            std::fs::write(
                &fake,
                format!("const char *bald_lto_runtime_identity(void) {{ return \"{}\"; }}", session.version()),
            )
            .unwrap();
            clang(&clang_path, &["-shared", "-fPIC"], &fake, &shared);
            let handle = bald_dynamic_library::library::DynamicLibrary::open(&shared).unwrap();
            let error = session.runtime().check_helper(&handle).unwrap_err();
            assert!(error.to_string().contains("different loaded runtimes"), "{error:#}");
        }
    }
    let bytes = std::fs::read(bitcode).unwrap();
    // Reopen after all previous Sessions drop, and concurrently request different
    // per-link optimization/scheduling. Global backend configuration stays fixed.
    std::thread::scope(|scope| {
        let mut tasks = Vec::new();
        for level in 0..4 {
            let library = &library;
            let adapter = &adapter;
            let bytes = &bytes;
            tasks.push(scope.spawn(move || {
                let backend = vec![format!("-O{level}")];
                let session = Session::open_with_options(library, &backend).unwrap();
                let input = NativeInput::new(bytes);
                assert!(input.metadata(&session).unwrap().symbols.iter().any(|(name, _)| name == b"answer"));
                let inputs = [&input];
                let mut link = session.native_link(
                    &inputs,
                    CompileOptions { threads: level + 1, cache_dir: None, backend: &backend, tuning: None },
                );
                let visible = ["answer".to_owned()];
                let objects = link
                    .compile_adapter::<false>(
                        adapter,
                        NativeSymbols { linker_redefined: false, visible: &visible, ..Default::default() },
                        None,
                    )
                    .unwrap()
                    .unwrap();
                assert!(!objects.is_empty());
            }));
        }
        for task in tasks {
            task.join().unwrap();
        }
    });
    let session = Session::open(&library).unwrap();
    let source = temp.path().join("calls.c");
    let bitcode = source.with_extension("bc");
    std::fs::write(&source, "int far(void); int used(void){return far();} int answer(void){return used()+1;}").unwrap();
    // The PE resolution requests below use undecorated names. A Darwin
    // host would otherwise emit _answer and _used instead.
    clang(&clang_path, &["--target=x86_64-pc-windows-msvc", "-emit-llvm", "-O2", "-c"], &source, &bitcode);
    let bytes = std::fs::read(bitcode).unwrap();
    let input = NativeInput::new(&bytes);
    let inputs = [&input];
    let options = CompileOptions { threads: 1, cache_dir: None, backend: &[], tuning: None };
    let mut last = Last::default();
    // A native object brings new names. Only `used`, which bitcode defines,
    // and `answer`, once a native object defines it too, change the code.
    for (visible, definitions, again) in [
        (&["answer"][..], &[][..], true),
        (&["answer"], &[], false),
        (&["answer", "far", "other"], &["far", "other"], false),
        (&["answer", "used"], &["far"], true),
        (&["answer", "used", "far"], &[], false),
        (&["answer", "used"], &["answer"], true),
        (&["answer"], &[], true),
    ] {
        let names = |names: &[&str]| names.iter().map(|&name| name.to_owned()).collect::<Vec<_>>();
        let objects = session
            .native_link(&inputs, options)
            .compile_adapter::<false>(
                &adapter,
                NativeSymbols { visible: &names(visible), definitions: &names(definitions), ..Default::default() },
                Some(&mut last),
            )
            .unwrap();
        assert_eq!(objects.is_some(), again, "{visible:?} {definitions:?}");
    }
}
