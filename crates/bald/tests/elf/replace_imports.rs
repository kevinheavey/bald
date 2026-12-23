//! Edited objects that refer to a shared library's functions.
use super::{TestDir, checked_log, route, stdout};
use bald_test_support_incremental::loader_view::assert_loads_like;
use std::process::Command;

/// An executable that is not position-independent publishes the address of
/// a function it imports where something points to that: its procedure
/// linkage entry, which a changed object points to as well. The unwind
/// records of C++ code do, to the personality function.
#[test]
fn a_fixed_executables_pointers_to_an_import_are_its_linkage_entry() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let flags = ["-O0", "-fno-pie", "-ffunction-sections", "-fdata-sections"];
    let source = |name: &str, extra: &str| {
        format!(
            "extern \"C\" int puts(const char *);\ntypedef int (*Say)(const char *);\n\
             Say say_{name} = puts;\nstruct Guard {{ int x; ~Guard() {{ x = 0; }} }};\nint f_{name}(int x);\n\
             Say code_{name}(int x) {{ Guard guard = {{f_{name}(x)}}; {extra} return puts; }}\n\
             int f_{name}(int x) {{ if (x > 5) throw x; return x; }}\n"
        )
    };
    let main = "extern \"C\" int printf(const char *, ...);\ntypedef int (*Say)(const char *);\n\
        extern Say say_a, say_b;\nSay code_a(int);\nSay code_b(int);\nint main() {\n  int caught = 0;\n\
        try { code_b(9); } catch (int x) { caught = x; }\n\
        printf(\"%d %d %d %d\\n\", say_a == say_b, say_a == code_a(1), code_a(2) == code_b(2), caught);\n\
        return say_b(\"said\") < 0;\n}\n";
    let compile = |t: &mut TestDir, name: &str, text: &str| {
        let path = t.path(name);
        std::fs::write(&path, text).unwrap();
        let object = path.with_extension("o");
        let mut command = Command::new("c++");
        command.args(flags).arg("-c").arg("-o").arg(&object).arg(&path);
        bald_test_support_base::elf_core::output_ok(&mut command, "compile C++");
        object
    };
    let inputs = [
        compile(&mut t, "main.cc", main),
        compile(&mut t, "a.cc", &source("a", "")),
        compile(&mut t, "b.cc", &source("b", "")),
    ];
    let relink = |t: &TestDir, image: &str| {
        checked_log(super::incremental_driver(t, "c++", &["-no-pie"], "out", image).args(&inputs))
    };
    relink(&t, "out");
    for extra in ["guard.x += x * 3;", "guard.x += x * 3; guard.x ^= x >> 2; guard.x -= f_b(1);"] {
        compile(&mut t, "b.cc", &source("b", extra));
        let log = relink(&t, "out");
        relink(&t, "fresh");
        assert_eq!(route(&log), "replace", "{log}");
        assert_eq!(stdout(&t.path("out"), &[]), stdout(&t.path("fresh"), &[]));
        assert_loads_like(&t.path("out"), &t.path("fresh"));
    }
}
