//! Which symbols a GCC LTO link exports (Wild's `lto-export-dynamic` tests,
//! whose expectations GNU ld 2.44 shares): the export options and version
//! scripts apply to definitions the plugin's merged module brings back, as
//! they would to the archive member's native code.

use super::*;

const DEFINITIONS: &str = "void foo(void) {}\nvoid bar(void) {}\n\
    __attribute__((visibility(\"hidden\"))) void hidden_export(void) {}\n\
    __attribute__((visibility(\"protected\"))) void protected_export(void) {}\n";
const CALLS: &str = "void foo(void); void bar(void);\n\
    __attribute__((visibility(\"hidden\"))) void hidden_export(void);\n\
    __attribute__((visibility(\"protected\"))) void protected_export(void);\n\
    void call_all(void) { foo(); bar(); hidden_export(); protected_export(); }\n";
const NAMES: [&str; 4] = ["foo", "bar", "protected_export", "hidden_export"];

/// Link `inputs` with `gcc -flto` through Bald and return the output's
/// defined dynamic symbols among [`NAMES`], and its `.symtab` listing.
fn exports(t: &TestDir, name: &str, args: &[&str], inputs: &[&Path]) -> (Vec<&'static str>, String) {
    let output = t.path(name);
    driver_output(t, "gcc", &[&["-flto", "-O2"][..], args].concat(), &output).args(inputs).checked_as(name);
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &output);
    let exported = NAMES.into_iter().filter(|name| dynsym_defines(&dynsym, name)).collect();
    (exported, readelf_stdout(&["-sW"], &output))
}

#[test]
fn gcc_lto_definitions_follow_the_export_options() {
    let Some(t) = elf_x86_64_host().then(TestDir::new) else {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return;
    };
    let ir = |flags: &[&str], name: &str, source: &str| {
        compile_with(&t, "gcc", &[&["-flto", "-O2"][..], flags].concat(), name, source)
    };
    let main = ir(&["-fPIE"], "main.c", &format!("{CALLS}int main(void) {{ call_all(); return 0; }}\n"));
    let object = ir(&["-fPIE"], "def.c", DEFINITIONS);
    let archive = t.path("libdef.a");
    Command::new("gcc-ar").arg("rc").arg(&archive).arg(&object).checked_output();
    let unreferenced = ir(&["-fPIE"], "unreferenced.c", "void unreferenced_export(void) {}\n");
    let unreferenced_archive = t.path("libunreferenced.a");
    Command::new("gcc-ar").arg("rc").arg(&unreferenced_archive).arg(&unreferenced).checked_output();
    let list = t.path("exports.list");
    std::fs::write(&list, "{\n  foo;\n};\n").unwrap();
    let list_arg = format!("-Wl,--export-dynamic-symbol-list={}", list.display());

    let pie = ["-pie", "-Wl,-z,now"];
    let (all, _) = exports(&t, "all", &[&pie[..], &["-Wl,--export-dynamic"]].concat(), &[&main, &archive]);
    assert_eq!(all, ["foo", "bar", "protected_export"], "--export-dynamic");
    for (name, option) in [("exact", "-Wl,--export-dynamic-symbol=foo"), ("list", list_arg.as_str())] {
        let (from_archive, _) = exports(&t, name, &[&pie[..], &[option]].concat(), &[&main, &archive]);
        assert_eq!(from_archive, ["foo"], "{option}, archive member");
        let (from_object, _) =
            exports(&t, &format!("{name}-object"), &[&pie[..], &[option]].concat(), &[&main, &object]);
        assert_eq!(from_object, ["foo"], "{option}, object");
    }
    // --export-dynamic-symbol does not extract an archive member.
    let (none, symtab) = exports(
        &t,
        "unreferenced",
        &[&pie[..], &["-Wl,--export-dynamic-symbol=unreferenced_export"]].concat(),
        &[&main, &archive, &unreferenced_archive],
    );
    assert!(none.is_empty() && !symtab.contains("unreferenced_export"), "{none:?}\n{symtab}");

    let pic_calls = ir(&["-fPIC"], "calls.c", CALLS);
    let pic_object = ir(&["-fPIC"], "pic-def.c", DEFINITIONS);
    let pic_archive = t.path("libpicdef.a");
    Command::new("gcc-ar").arg("rc").arg(&pic_archive).arg(&pic_object).checked_output();
    let map = t.path("exports.map");
    std::fs::write(&map, "{\n  global: foo;\n  local: *;\n};\n").unwrap();
    let shared = ["-shared", "-Wl,-z,now"];
    let (default, _) = exports(&t, "libdefault.so", &shared, &[&pic_calls, &pic_archive]);
    assert_eq!(default, ["foo", "bar", "protected_export"], "-shared");
    let script = format!("-Wl,--version-script={}", map.display());
    let (scripted, _) = exports(&t, "libscripted.so", &[&shared[..], &[&script]].concat(), &[&pic_calls, &pic_archive]);
    assert_eq!(scripted, ["foo"], "--version-script");
    let (excluded, _) = exports(
        &t,
        "libexcluded.so",
        &[&shared[..], &["-Wl,--exclude-libs=libpicdef.a"]].concat(),
        &[&pic_calls, &pic_archive],
    );
    assert!(excluded.is_empty(), "--exclude-libs=libpicdef.a: {excluded:?}");
}
