#![cfg(target_os = "linux")]
use bald_test_support_base::elf_core::output_ok;
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

use bald_test_support_base::bald_as;
use bald_test_support_lld::{Flavor, reference_lld_path};

/// The address of `name` in `.symtab`.
fn symbol_address(file: &Path, name: &str) -> String {
    let out = output_ok(Command::new("nm").arg(file), "nm");
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let line = text.lines().find(|line| line.split_whitespace().nth(2) == Some(name)).expect("symbol in nm output");
    format!("0x{}", line.split_whitespace().next().expect("address"))
}

/// The `.symtab` order of the global and weak symbols in `names`.
fn symtab_order(file: &Path, names: &[&str]) -> Vec<String> {
    let out = output_ok(Command::new("readelf").args(["-sW"]).arg(file), "readelf -s");
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let symtab = text.split("Symbol table '.symtab'").nth(1).expect(".symtab present");
    symtab
        .lines()
        .filter_map(|line| line.split_whitespace().nth(7))
        .filter(|name| names.contains(name))
        .map(str::to_owned)
        .collect()
}

/// Same-address aliases of one function may appear in any `.symtab` order
/// (clanker-docs/output-order-policy.md), so llvm-symbolizer, which names an
/// address after the last such alias, must print one of them. Every alias
/// keeps its entry, and the output is the same whatever the thread count.
#[test]
fn command_line_alias_symbolization_names_a_defining_alias_deterministically() {
    skip_unless!(tools_available(&["clang", "nm", "readelf", "llvm-symbolizer"]));
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    std::fs::write(
        dir.join("al.c"),
        "int impl(int x) { return x + 1; }\n\
         int alias_z(int) __attribute__((alias(\"impl\")));\n\
         int alias_a(int) __attribute__((alias(\"impl\")));\n\
         int alias_m(int) __attribute__((weak, alias(\"impl\")));\n\
         int main(int c, char **v) { return alias_a(c) + alias_z(c) + alias_m(c); }\n",
    )
    .expect("write al.c");
    output_ok(Command::new("clang").current_dir(dir).args(["-O1", "-c", "al.c", "-o", "al.o"]), "clang -c");
    let bald = bald_as(dir, "ld.lld");
    let names = ["impl", "alias_m", "alias_z", "alias_a"];
    let mut previous: Option<Vec<u8>> = None;
    for threads in ["--threads=1", "--threads=4", "--threads=8"] {
        output_ok(
            Command::new("clang")
                .current_dir(dir)
                .env("BALD_CACHE", "0")
                .arg("-fuse-ld=lld")
                .arg(format!("--ld-path={}", bald.display()))
                .arg(format!("-Wl,{threads}"))
                .args(["al.o", "-o", "bald"]),
            "bald",
        );
        let file = dir.join("bald");
        let mut order = symtab_order(&file, &names);
        order.sort();
        let mut expected = names.map(str::to_owned);
        expected.sort();
        assert_eq!(order, expected, "{threads}: every alias keeps its .symtab entry");
        let address = symbol_address(&file, "impl");
        let out = output_ok(
            Command::new("llvm-symbolizer").arg(format!("--obj={}", file.display())).arg(&address),
            "llvm-symbolizer",
        );
        let name = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or_default().to_owned();
        assert!(names.contains(&name.as_str()), "{threads}: symbolized as {name:?}");
        let bytes = std::fs::read(&file).expect("read output");
        if let Some(previous) = &previous {
            assert!(&bytes == previous, "{threads} changed the output");
        }
        previous = Some(bytes);
    }
}

#[test]
fn lld_emitted_relocations_follow_global_insertion_order() {
    skip_unless!(tools_available(&["clang", "readelf"]));
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("refs.s"),
        ".text\n.globl _start,z,a\n_start: ret\nz: ret\na: ret\n.data\n.quad z\n.quad a\n",
    )
    .unwrap();
    output_ok(Command::new("clang").current_dir(dir.path()).args(["-c", "refs.s", "-o", "refs.o"]), "assemble");
    let mut results = Vec::new();
    for (linker, out) in [(reference_lld_path(Flavor::LdLld), "ref"), (bald_as(dir.path(), "ld.lld"), "bald")] {
        output_ok(
            Command::new(linker).current_dir(dir.path()).env("BALD_CACHE", "0").args([
                "--emit-relocs",
                "refs.o",
                "-o",
                out,
            ]),
            "link",
        );
        let dump = output_ok(Command::new("readelf").current_dir(dir.path()).args(["-rW", out]), "read relocations");
        let names: Vec<_> = String::from_utf8_lossy(&dump.stdout)
            .lines()
            .filter_map(|line| {
                let fields: Vec<_> = line.split_whitespace().collect();
                (fields.get(2) == Some(&"R_X86_64_64")).then(|| fields[4].to_owned())
            })
            .collect();
        results.push(names);
    }
    assert_eq!(results[0], ["z", "a"]);
    assert_eq!(results[1], results[0]);
}
