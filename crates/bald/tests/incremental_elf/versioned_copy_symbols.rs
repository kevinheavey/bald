use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::driver;
use std::path::{Path, PathBuf};
use std::process::Command;

const FLAGS: &[&str] = &["-O0", "-fPIE", "-ffunction-sections", "-fdata-sections", "-fasynchronous-unwind-tables"];

fn link(t: &TestDir, inputs: &[PathBuf], cold: bool) -> String {
    let mut command = driver(t, "cc");
    command
        .args(["-pie", "-Wl,--incremental,--no-fork,--gc-sections,--stats", "-o"])
        .arg(t.path(if cold { "fresh" } else { "out" }))
        .args(inputs)
        .env("BALD_CACHE", if cold { "0".into() } else { t.path("cache") });
    String::from_utf8_lossy(&output_ok(&mut command, "COPY relink").stderr).into_owned()
}

fn run(image: &Path) -> Vec<u8> {
    Command::new(image).env("LD_LIBRARY_PATH", image.parent().unwrap()).checked_as("COPY executable").stdout
}

#[test]
fn versioned_stderr_copy_is_reused_for_structural_edits() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.obj(
        "main.c",
        "#include <stdio.h>\nint value(int); int main(void) { printf(\"%d\\n\", value(2)); return 0; }",
        FLAGS,
    );
    let old = "#include <stdio.h>\nint spare(void) { return 7; } int value(int x) { return x + (stderr != 0); }";
    let value = t.obj("value.c", old, FLAGS);
    let inputs = [main, value];
    link(&t, &inputs, false);
    let relocations = Command::new("readelf").args(["-rW"]).arg(t.path("out")).checked_as("COPY relocations");
    assert!(
        String::from_utf8_lossy(&relocations.stdout)
            .lines()
            .any(|l| l.contains("R_X86_64_COPY") && l.contains("stderr@"))
    );
    for body in
        ["volatile int y = x; return y + 5 + (stderr != 0);", "volatile int y = x; return y + 8 + (stderr != 0);"]
    {
        t.obj("value.c", &format!("#include <stdio.h>\nint value(int x) {{ {body} }}"), FLAGS);
        let log = link(&t, &inputs, false);
        assert!(log.contains("replace-link"), "{log}");
        link(&t, &inputs, true);
        assert_eq!(run(&t.path("out")), run(&t.path("fresh")));
        assert!(link(&t, &inputs, false).contains("null-link"));
    }
}

#[test]
fn removing_the_last_copy_reference_requires_a_full_link() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.obj(
        "main.c",
        "#include <stdio.h>\nint value(void); int main(void) { printf(\"%d\\n\", value()); return 0; }",
        FLAGS,
    );
    let value = t.obj(
        "value.c",
        "#include <stdio.h>\nint spare(void) { return 7; } int value(void) { return stderr != 0; }",
        FLAGS,
    );
    let inputs = [main, value];
    link(&t, &inputs, false);
    t.obj("value.c", "int value(void) { volatile int n = 9; return n + 1; }", FLAGS);
    let log = link(&t, &inputs, false);
    assert!(log.contains("an import lost its last strong reference"), "{log}");
    assert!(!log.contains("replace-link"), "{log}");
    link(&t, &inputs, true);
    assert_eq!(run(&t.path("out")), run(&t.path("fresh")));
}

#[test]
fn changed_default_version_of_copied_data_requires_a_full_link() {
    let Some(mut t) = TestDir::x86_64() else { return };
    std::fs::write(t.path("versions.map"), "V1 {}; V2 {} V1;").unwrap();
    let library = t.path("libcopy.so");
    let directory = t.path("");
    let build = |version| {
        let source = format!(
            "int one = 11; int two = 29;\n__asm__(\".symver one,datum{}V1\");\n__asm__(\".symver two,datum{}V2\");\n",
            if version == 1 { "@@" } else { "@" },
            if version == 2 { "@@" } else { "@" }
        );
        std::fs::write(directory.join("versions.c"), source).unwrap();
        Command::new("cc")
            .args(["-shared", "-fPIC", "-Wl,-soname,libcopy.so"])
            .arg(format!("-Wl,--version-script={}", directory.join("versions.map").display()))
            .arg(directory.join("versions.c"))
            .arg("-o")
            .arg(&library)
            .checked_as("versioned data DSO");
    };
    build(1);
    let main = t.obj(
        "main.c",
        "#include <stdio.h>\nint value(void); int main(void) { printf(\"%d\\n\", value()); return 0; }",
        FLAGS,
    );
    let value =
        t.obj("value.c", "extern int datum; int spare(void) { return 1; } int value(void) { return datum; }", FLAGS);
    let inputs = [main, value, library.clone()];
    link(&t, &inputs, false);
    assert_eq!(run(&t.path("out")), b"11\n");
    build(2);
    t.obj("value.c", "extern int datum; int value(void) { volatile int n = datum; return n; }", FLAGS);
    let log = link(&t, &inputs, false);
    assert!(!log.contains("replace-link") && !log.contains("patch-link"), "{log}");
    link(&t, &inputs, true);
    assert_eq!(run(&t.path("out")), b"29\n");
    assert_eq!(run(&t.path("out")), run(&t.path("fresh")));
}

/// Which library must define each version, whatever the order.
fn required(image: &Path) -> Vec<(String, String)> {
    let shown = Command::new("readelf").arg("-VW").arg(image).checked_as("version requirements");
    let mut library = String::new();
    let mut required = Vec::new();
    for line in String::from_utf8_lossy(&shown.stdout).lines() {
        let after = |key| line.split_once(key).map(|(_, rest)| rest.split_whitespace().next().unwrap().to_owned());
        library = after(" File: ").unwrap_or(library);
        required.extend(after("   Name: ").map(|version| (library.clone(), version)));
    }
    required.sort();
    required
}

#[test]
fn a_new_import_requires_its_version_of_the_library_that_it_binds_to() {
    let Some(mut t) = TestDir::x86_64() else { return };
    std::fs::write(t.path("versions.map"), "V1 { global: *; };").unwrap();
    let library = |name: &str, source: &str| {
        std::fs::write(t.path("library.c"), source).unwrap();
        let output = t.path(name);
        Command::new("cc")
            .args(["-shared", "-fPIC", &format!("-Wl,-soname,{name}")])
            .arg(format!("-Wl,--version-script={}", t.path("versions.map").display()))
            .arg(t.path("library.c"))
            .arg("-o")
            .arg(&output)
            .checked_as("versioned library");
        output
    };
    // Both define `both`, and only the second one is required at first.
    let first = library("libfirst.so", "int both(void) { return 1; }");
    let second = library("libsecond.so", "int both(void) { return 2; } int other(void) { return 7; }");
    let main = t.obj(
        "main.c",
        "#include <stdio.h>\nint other(void), side(void); int main(void) { printf(\"%d\\n\", other() * 100 + side()); return 0; }",
        FLAGS,
    );
    let side = t.obj("side.c", "int side(void) { return 3; }", FLAGS);
    let inputs = ["-Wl,--no-as-needed".into(), main, side, first, second];
    link(&t, &inputs, false);
    t.obj("side.c", "int both(void); int side(void) { int n = both(); return n * 10 + both(); }", FLAGS);
    let log = link(&t, &inputs, false);
    assert!(log.contains("replace-link"), "{log}");
    link(&t, &inputs, true);
    assert_eq!(run(&t.path("out")), b"711\n");
    assert_eq!(run(&t.path("out")), run(&t.path("fresh")));
    let needs = required(&t.path("out"));
    assert!(needs.contains(&("libfirst.so".into(), "V1".into())), "{needs:?}");
    assert_eq!(needs, required(&t.path("fresh")));
}
