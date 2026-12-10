use std::fs;
use std::process::Command;

use serde_json::json;

use super::super::successful;
use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain and a thin-archive archiver"]
fn discovers_link_inputs_and_rewrites_saved_build_paths() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    fs::create_dir_all(root.join("build/obj")).unwrap();
    fs::create_dir_all(root.join("build/lib")).unwrap();
    for name in ["main.o", "member.o"] {
        fs::write(root.join("build/obj").join(name), b"\x7fELF").unwrap();
    }
    fs::write(root.join("app.map"), "{ global: *; };\n").unwrap();
    successful(Command::new("ar").current_dir(root).args(["rcT", "build/lib/libthin.a", "build/obj/member.o"]));
    let arguments = [
        "-pie",
        "-dynamic-linker",
        "/bin/sh",
        "-o",
        "build/unit-test/test_x.tmp",
        "build/obj/main.o",
        "--start-lib",
        "build/lib/libthin.a",
        "--end-lib",
        "--version-script=app.map",
        "-Lbuild/lib",
        "-lm",
        "/bin/sh",
    ];
    let corpus = root.join("corpus");
    fs::create_dir(&corpus).unwrap();
    fs::write(
        corpus.join("links.json"),
        serde_json::to_vec(&json!({"links": [{"argv": arguments, "output": "unit-test/test_x"}], "system_inputs": {}}))
            .unwrap(),
    )
    .unwrap();
    let result = evaluate(
        r#"from pathlib import Path
bench = load_script("bench-build.py")
root, argv = data
loaded = bench.Corpus(Path(root) / "corpus")
result = {
    "inputs": bench.link_inputs(argv, Path(root)),
    "relative": bench.build_relative(argv),
    "rewritten": loaded.argv(loaded.links[0], Path("/out/test_x.tmp"), {"build/obj/main.o": "/edit/main.o"}),
    "changed": loaded.changed_system_inputs(),
}"#,
        json!([root, arguments]),
    );
    assert_eq!(
        result["inputs"],
        json!([["build/obj/main.o", "build/lib/libthin.a", "build/obj/member.o", "app.map"], ["/bin/sh"]])
    );
    assert_eq!(result["relative"], "unit-test/test_x");
    let rewritten: Vec<String> = serde_json::from_value(result["rewritten"].clone()).unwrap();
    assert!(rewritten.windows(2).any(|pair| pair == ["-o", "/out/test_x.tmp"]));
    assert!(rewritten.iter().any(|arg| arg == "/edit/main.o"));
    assert!(!rewritten.iter().any(|arg| arg == "build/obj/main.o"));
    assert_eq!(result["changed"], json!([]));
}
