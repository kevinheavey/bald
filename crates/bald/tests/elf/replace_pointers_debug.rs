//! What the debug information of an object says of a function an edit of
//! another moves: Clang gives the address of a function that is a
//! template's argument, or that a variable without a place holds.
use super::{TestDir, driver_relink, output_ok, route, stdout};
use bald_elf64_view::Elf64View;
use bald_test_support_base::elf_tools::{available, sym_addr_opt};
use std::path::{Path, PathBuf};
use std::process::Command;

const MAIN: &str = "#include <stdio.h>\nint user(int), other(int), moving(int), second(int);\n\
    int main(void) { printf(\"%d\\n\", user(3) + other(4) + moving(5) + second(6)); return 0; }\n";
const PIE: &[&str] = &["-O0", "-fPIE", "-ffunction-sections", "-fdata-sections", "-g"];

fn user(name: &str, more: &str) -> String {
    format!(
        "extern \"C\" int moving(int), second(int);\ntemplate<int (*F)(int)> struct Call {{ int call(int x) {{ return F(x); }} }};\n\
         extern \"C\" int {name}(int x) {{ Call<moving> a; Call<second> b; {more} return a.call(x) - b.call(x); }}\n"
    )
}

fn moving(first: usize, second: usize) -> String {
    let body = |count| "x = x * 7 + (x >> 3) + calls++;\n".repeat(count);
    format!(
        "static int calls;\nint moving(int x) {{ {} return x; }}\nint second(int x) {{ {} return x; }}\n",
        body(first),
        body(second)
    )
}

fn clang(t: &TestDir, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let (source, object) = (t.write(name, source), t.path(name).with_extension("o"));
    output_ok(Command::new("clang++").arg("-c").args(PIE).args(flags).arg(source).arg("-o").arg(&object), "clang++");
    object
}

/// How often the sections with addresses in debug information hold that
/// of `function`.
fn told(image: &Path, function: &str) -> usize {
    let address = sym_addr_opt(image, function).unwrap();
    let data = std::fs::read(image).unwrap();
    let view = Elf64View::parse(&data).unwrap();
    let addresses = [&b".debug_info"[..], b".debug_addr", b".debug_loc", b".debug_loclists"];
    let sections = view.sections().filter(|&section| addresses.iter().any(|name| view.section_name_eq(section, name)));
    let count = |section: bald_elf64_view::SectionHeader<'_>| {
        assert_eq!(section.flags() & bald_elf_types::SHF_COMPRESSED, 0);
        let bytes = &data[section.file_range(data.len()).unwrap()];
        bytes.windows(8).filter(|bytes| **bytes == address.to_le_bytes()).count()
    };
    sections.map(count).sum()
}

/// Link the edited objects over the last image and alone: the first has to
/// be a patch, and to say as much of each function's address. (`left` is
/// how much more it may hold: what the edited object had before.)
#[track_caller]
fn relink(t: &TestDir, link: &[&str], inputs: &[PathBuf], left: usize) {
    let log = driver_relink(t, link, "out", "out", inputs);
    driver_relink(t, link, "out", "fresh", inputs);
    assert_eq!(route(&log), "replace", "{log}");
    assert!(log.contains("1 objects changed, 0 added"), "{log}");
    let [out, fresh] = ["out", "fresh"].map(|name| t.path(name));
    assert_eq!(stdout(&out, &[]), stdout(&fresh, &[]), "{log}");
    for function in ["moving", "second"] {
        let count = told(&fresh, function);
        // Its own unit's, and that of each of the two.
        assert!(count >= 3, "{count} of {function}");
        let found = told(&out, function);
        assert!((count..=count + left).contains(&found), "{found} for {count} of {function}: {log}");
    }
}

#[test]
fn debug_information_names_where_a_function_moved() {
    bald_test_support_host_tools::skip_unless!(available("clang++"));
    // DWARF 5 has the addresses apart.
    for dwarf in [&["-gdwarf-4"], &["-gdwarf-5"]] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let mut inputs = vec![
            t.obj("main.c", MAIN, PIE),
            clang(&t, "user.cc", &user("user", ""), dwarf),
            clang(&t, "other.cc", &user("other", ""), dwarf),
            t.obj("moving.c", &moving(1, 1), PIE),
        ];
        let link = ["-pie"];
        driver_relink(&t, &link, "out", "out", &inputs);
        // Each unit has a function once or more, and so has its own.
        for (first, second) in [(40, 1), (40, 90), (120, 200), (1, 1)] {
            t.obj("moving.c", &moving(first, second), PIE);
            relink(&t, &link, &inputs, 0);
        }
        // One a patch laid out again has its description elsewhere.
        inputs[1] = clang(&t, "user.cc", &user("user", "x += x * x - 3; x ^= x >> 2; x += x * x - 5;"), dwarf);
        relink(&t, &link, &inputs, 1);
        for (first, second) in [(40, 200), (150, 300)] {
            t.obj("moving.c", &moving(first, second), PIE);
            relink(&t, &link, &inputs, 0);
        }
    }
}

/// GCC tells the address only of a function of the same object, which may
/// be another's copy: here of an inline function the edited object has too.
#[test]
fn gcc_names_where_a_function_of_two_objects_moved() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let shared = |statements: usize| {
        let body = "x = x * 7 + (x >> 3);\n".repeat(statements);
        format!("__attribute__((weak)) int moving(int x) {{ {body} return x; }}\n")
    };
    let calls = "int take(int (*)(int), int);\n";
    let user = format!("{calls}{}int user(int x) {{ return take(moving, x) + 1; }}\n", shared(1));
    let main = "#include <stdio.h>\nint user(int), take(int (*)(int), int);\n\
        int main(void) { printf(\"%d\\n\", user(3)); return 0; }\n";
    let edited = |statements| format!("{}int take(int (*f)(int), int x) {{ return f(x); }}\n", shared(statements));
    let flags = [PIE, &["-O1", "-fno-inline", "-fno-pie"]].concat();
    let inputs = [t.obj("edited.c", &edited(1), &flags), t.obj("user.c", &user, &flags), t.obj("main.c", main, &flags)];
    let link = ["-no-pie"];
    driver_relink(&t, &link, "out", "out", &inputs);
    for statements in [40, 90] {
        t.obj("edited.c", &edited(statements), &flags);
        let log = driver_relink(&t, &link, "out", "out", &inputs);
        driver_relink(&t, &link, "out", "fresh", &inputs);
        assert_eq!(route(&log), "replace", "{log}");
        // The edited object's unit has it, and the other's call.
        let [out, fresh] = ["out", "fresh"].map(|name| told(&t.path(name), "moving"));
        assert!(fresh >= 2, "{fresh}");
        assert_eq!(out, fresh, "{log}");
    }
}

/// Nothing is written over in sections the link compressed. Their
/// descriptions are whole, if of the jump.
#[test]
fn compressed_debug_information_stays_whole() {
    bald_test_support_host_tools::skip_unless!(available("clang++"));
    let Some(mut t) = TestDir::x86_64() else { return };
    let plain = &PIE[..PIE.len() - 1];
    let inputs = [
        t.obj("main.c", MAIN, plain),
        clang(&t, "user.cc", &user("user", ""), &["-gdwarf-4"]),
        clang(&t, "other.cc", &user("other", ""), &["-gdwarf-4"]),
        t.obj("moving.c", &moving(1, 1), plain),
    ];
    let link = ["-pie", "-Wl,--compress-debug-sections=zlib"];
    driver_relink(&t, &link, "out", "out", &inputs);
    let dump = |t: &TestDir| {
        let out = Command::new("readelf").args(["-W", "--debug-dump=info"]).arg(t.path("out")).output().unwrap();
        (out.stdout, out.stderr)
    };
    let before = dump(&t);
    t.obj("moving.c", &moving(40, 40), plain);
    let log = driver_relink(&t, &link, "out", "out", &inputs);
    assert_eq!(route(&log), "replace", "{log}");
    assert!(dump(&t) == before, "{log}");
}
