use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

const PIPELINES: [(&str, &str); 4] = [
    ("bald-elf", "bald-elf-driver"),
    ("bald-macho", "bald-macho-driver"),
    ("bald-pe", "bald-pe-driver"),
    ("bald-wasm", "bald-wasm-frontend"),
];

fn dependencies(package: &str) -> BTreeSet<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tree = Command::new(env!("CARGO"))
        .current_dir(root)
        .args(["tree", "--locked", "-p", package, "-e", "normal", "--prefix", "none", "--format", "{p}"])
        .output()
        .expect("run cargo tree");
    assert!(tree.status.success(), "cargo tree for {package}: {}", String::from_utf8_lossy(&tree.stderr));
    String::from_utf8(tree.stdout)
        .expect("cargo tree prints UTF-8 package names")
        .lines()
        .filter_map(|line| line.split_whitespace().next().map(str::to_owned))
        .collect()
}

#[test]
#[ignore = "release dependency check"]
fn standalone_dependency_isolation() {
    for (package, expected_pipeline) in PIPELINES {
        let names = dependencies(package);
        let linked: Vec<_> = PIPELINES.iter().map(|&(_, pipeline)| pipeline).filter(|&p| names.contains(p)).collect();
        assert_eq!(linked, [expected_pipeline], "{package} executable pipelines");
        assert!(!names.contains("bald"), "{package} depends on universal bald");
    }

    let executables = ["bald", "bald-lto-build", "bald-elf", "bald-macho", "bald-pe", "bald-wasm"];
    for package in executables {
        let library = format!("{package}-lib");
        let names = dependencies(&library);
        let cli: Vec<_> = executables.into_iter().filter(|&executable| names.contains(executable)).collect();
        assert!(cli.is_empty(), "{library} depends on command-line packages: {cli:?}");
    }
}
