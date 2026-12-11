use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn generated_sources_are_repeatable_and_cover_tls_ifunc_and_freestanding_entry() {
    let result = evaluate(
        r#"gen = load_script("generate-cross-elf-corpus.py", "cross_corpus")
result = [*[gen.tu_source(3, 50, 40, ifunc=True, pad=4096) for _ in range(2)],
          gen.tu_source(3, 50, 40, ifunc=False, pad=0), gen.main_source(10, 1, True),
          gen.main_source(10, 0, False), gen.TARGETS]"#,
        Value::Null,
    );
    assert_eq!(result[0], result[1]);
    let source = result[0].as_str().unwrap();
    for feature in [
        "aligned(64)",
        "tls_model(\"local-dynamic\")",
        "tls_model(\"initial-exec\")",
        "__attribute__((common))",
        "__attribute__((weak))",
        "ifunc(\"resolve_3\")",
        ".space 4096",
        "int (*const tab_3",
    ] {
        assert!(source.contains(feature), "{feature}");
    }
    let ordinary = result[2].as_str().unwrap();
    assert!(!ordinary.contains("ifunc") && !ordinary.contains(".space"));
    let hosted = result[3].as_str().unwrap();
    assert!(hosted.contains("printf") && !hosted.contains("_start"));
    let freestanding = result[4].as_str().unwrap();
    assert!(freestanding.contains("void _start(void)") && freestanding.contains("__tls_get_addr"));
    let targets = result[5].as_object().unwrap();
    assert!(!targets.is_empty());
    for (name, config) in targets {
        assert!(config["emulation"].as_str().is_some_and(|value| !value.is_empty()), "{name}");
        if config["qemu"].as_str().is_some_and(|value| !value.is_empty()) {
            assert!(
                config["hosted"].as_bool() == Some(true)
                    && config["sysroot"].as_str().is_some_and(|value| !value.is_empty()),
                "{name}: {config}"
            );
        }
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn generated_cross_translation_units_only_call_defined_functions() {
    let (units, functions) = (7, 20);
    let result = evaluate(
        r#"gen = load_script("generate-cross-elf-corpus.py", "cross_corpus")
units, functions = data
result = [gen.tu_source(i, units, functions, ifunc=False, pad=0) for i in range(units)]"#,
        json!([units, functions]),
    );
    let defined: std::collections::BTreeSet<_> =
        (0..units).flat_map(|i| (0..functions).map(move |j| format!("f_{i}_{j}"))).collect();
    let sources: Vec<String> = serde_json::from_value(result).unwrap();
    assert_eq!(sources.len(), units);
    let mut calls = 0;
    for source in sources {
        for line in source.lines().filter(|line| line.starts_with("int f_")) {
            if let Some(name) = line.strip_suffix("(int);") {
                calls += 1;
                assert!(defined.contains(&name[4..]), "{name}");
            }
        }
    }
    assert!(calls > 0);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn cross_driver_extracts_arguments_and_checks_plausibility() {
    let gnu = concat!(
        "gcc version 13\n \"/usr/libexec/gcc/cc1\" \"-quiet\" \"x.c\"\n",
        " /usr/libexec/gcc/x86_64-linux-gnu/13/collect2 -plugin /p/liblto.so ",
        "-plugin-opt=/p/lto-wrapper --sysroot=/ --build-id -m elf_x86_64 -pie -o OUT /lib/Scrt1.o a.o -lc\n"
    );
    let clang = " \"/usr/bin/ld\" \"-pie\" \"-m\" \"elf64lriscv\" \"-o\" \"OUT\" \"a.o\"\n";
    let result = evaluate(
        r#"gen = load_script("generate-cross-elf-corpus.py", "cross_corpus")
bench = load_script("bench-cross-elf.py", "cross_bench")
arguments, runs = data
try:
    bench.parse_linker("bald")
except Exception as e:
    error = str(e)
else:
    error = None
result = [[gen.driver_link_arguments(text) for text in arguments],
          [bench.plausible(tuple(run)) for run in runs],
          bench.parse_linker("bald=target/release/bald --no-fork"), error]"#,
        json!([[gnu, clang], [[0, "123\n"], [1, "124\n"], [-11, ""], [0, ""], ["link failed: x"]]]),
    );
    assert_eq!(
        result[0],
        json!([
            ["--build-id", "-m", "elf_x86_64", "-pie", "/lib/Scrt1.o", "a.o", "-lc"],
            ["-pie", "-m", "elf64lriscv", "a.o"]
        ])
    );
    assert_eq!(result[1], json!([true, true, false, false, false]));
    assert_eq!(result[2], json!(["bald", ["target/release/bald", "--no-fork"]]));
    assert!(result[3].as_str().is_some_and(|error| !error.is_empty()));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn cross_workloads_relocate_captured_inputs_and_cover_supported_reference_drivers() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    for name in ["inputs/src/main.o", "inputs/usr/lib/crt2.o", "inputs/usr/lib/libc.a"] {
        let path = root.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, b"").unwrap();
    }
    let args = [
        "-m",
        "i386pep",
        "-o",
        "out/a.exe",
        "main.o",
        "/usr/lib/../lib/crt2.o",
        "-L/usr/lib",
        "-L",
        "/usr/lib",
        "-L/missing",
        "-lc",
        "--gc-sections",
    ];
    let result = evaluate(
        r#"from pathlib import Path
prepare = load_script("prepare-linux-cross.py", "linux_cross_prepare")
bench = load_script("bench-linux-cross.py", "linux_cross_bench")
root, argv = data
args, built = prepare.relocate(argv, Path("/src"), Path(root))
result = [args, str(built), sorted({flavor for flavor, _ in prepare.RUST_TARGETS.values()} | {"darwin", "link"}),
          prepare.REFERENCE, bench.REFERENCE]"#,
        json!([root, args]),
    );
    assert_eq!(
        result[0],
        json!([
            "-m",
            "i386pep",
            "-o",
            "{output}",
            "inputs/src/main.o",
            "inputs/usr/lib/crt2.o",
            "-Linputs/usr/lib",
            "-L",
            "inputs/usr/lib",
            "-L/missing",
            "-lc",
            "--gc-sections"
        ])
    );
    assert_eq!(result[1], json!(Path::new("/src/out/a.exe")));
    let references = result[4].as_object().unwrap();
    for flavor in result[2].as_array().unwrap() {
        assert!(references.contains_key(flavor.as_str().unwrap()), "{flavor}");
    }
    assert_eq!(result[3], result[4]);
}
