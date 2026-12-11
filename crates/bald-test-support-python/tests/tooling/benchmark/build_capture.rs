use std::fs;

use serde_json::json;

use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn discovers_link_inputs_and_rewrites_saved_build_paths() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    fs::create_dir_all(root.join("build/obj")).unwrap();
    fs::create_dir_all(root.join("build/lib")).unwrap();
    for name in ["main.o", "member.o"] {
        fs::write(root.join("build/obj").join(name), b"\x7fELF").unwrap();
    }
    fs::write(root.join("app.map"), "{ global: *; };\n").unwrap();
    // A GNU thin archive of build/obj/member.o, byte for byte as `ar rcT`
    // writes it (BSD ar, as on macOS, writes no thin archives): a long-name
    // table naming the member by its path from the archive's directory, and
    // the member's header, whose bytes stay in that file.
    let names = "../obj/member.o/\n\n";
    let archive = format!(
        "!<thin>\n{:<48}{:<10}`\n{names}{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
        "//",
        names.len(),
        "/0",
        0,
        0,
        0,
        644,
        4
    );
    fs::write(root.join("build/lib/libthin.a"), archive).unwrap();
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
