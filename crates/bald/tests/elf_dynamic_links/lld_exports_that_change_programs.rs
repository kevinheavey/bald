//! LLD 23 exports two kinds of names in a way that makes a program use another
//! definition than it does with GNU ld. Bald keeps GNU ld's result in both modes.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_host_tools::gcc_links::GccLinks;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_host_tools::{gnu_ld, have};
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::process::Command;

/// The exit status of `args` linked by GNU ld, LLD, Bald as ld.bfd and Bald
/// as ld.lld, and whether the program exports `name`.
fn results(t: &GccLinks, args: &[&str], name: &str) -> [(i32, bool); 4] {
    let lld = reference_lld_path(Flavor::LdLld);
    let linkers = [
        (t.linker_dir("gnu", "ld.bfd", Some(&gnu_ld())), "bfd"),
        (t.linker_dir("lld", "ld.lld", Some(&lld)), "lld"),
        (t.linker_dir("bald-gnu", "ld.bfd", None), "bfd"),
        (t.linker_dir("bald-lld", "ld.lld", None), "lld"),
    ];
    linkers.map(|(folder, fuse)| {
        t.link(&folder, fuse, args, "out");
        let run =
            Command::new(t.path("out")).current_dir(t.path("")).env("LD_LIBRARY_PATH", t.path("")).output().unwrap();
        let exported = readelf_stdout(&["--dyn-syms", "-W"], &t.path("out")).lines().any(|row| {
            let fields: Vec<&str> = row.split_whitespace().collect();
            fields.len() > 7 && fields[6] != "UND" && fields[7].split('@').next() == Some(name)
        });
        (run.status.code().unwrap(), exported)
    })
}

/// A library asks for `answer@V`, which the program defines as `answer@@V`.
/// LLD exports it only if a library of the command defines it as well, or if the
/// program spells it `answer@V`. Otherwise the library uses another
/// definition, or the program does not start.
#[test]
fn a_default_version_answers_a_library_that_asks_for_that_version() {
    skip_unless!(elf_x86_64_host() && have(&["gcc"]));
    let t = GccLinks::new();
    t.write("versions.map", "V { global: answer; };\n");
    t.write("provider.c", "int answer(void) { return 42; }\n");
    t.run("gcc", &["-shared", "-fPIC", "provider.c", "-Wl,--version-script=versions.map", "-o", "libprovider.so"]);
    t.write("ask.c", "int answer(void);\nint ask(void) { return answer(); }\n");
    t.run("gcc", &["-shared", "-fPIC", "ask.c", "./libprovider.so", "-Wl,-soname,libask.so", "-o", "libask.so"]);
    let main = t.obj("main", "int ask(void);\nint main(void) { return ask(); }\n", &[]);
    for (spelling, provider, lld) in [
        ("answer@@V", &[][..], (42, false)),
        ("answer@@V", &["./libprovider.so"], (77, true)),
        ("answer@V", &[], (77, true)),
    ] {
        let source = format!("__asm__(\".symver own,{spelling},remove\");\nint own(void) {{ return 77; }}\n");
        let own = t.obj("own", &source, &[]);
        // GNU ld and LLD must find what `libask.so` needs, or not care.
        let link =
            [&[main.as_str(), &own, "./libask.so", "-Wl,-rpath-link,.", "-Wl,--allow-shlib-undefined"], provider]
                .concat();
        let expected = (77, true);
        assert_eq!(results(&t, &link, "answer"), [expected, lld, expected, expected], "{spelling} {provider:?}");
    }
}

/// `twin` is another name of the copied variable, but an earlier library
/// defines it too, and the loader would find that one. LLD exports the copy as
/// `twin`, which also replaces the variable of the earlier library.
#[test]
fn a_copy_leaves_a_name_to_the_earlier_library_that_defines_it() {
    skip_unless!(elf_x86_64_host() && have(&["gcc"]));
    let t = GccLinks::new();
    t.dso("earlier", "int twin = 42;\nint read_earlier(void) { return twin; }\n");
    t.dso(
        "names",
        "int count = 7;\nextern int twin __attribute__((alias(\"count\")));\n\
         int read_twin(void) { return twin; }\nint read_count(void) { return count; }\n",
    );
    t.write(
        "main.c",
        "extern int count;\nint read_twin(void), read_count(void), read_earlier(void);\n\
         int main(void) {\n\
           count = 29;\n\
           if (read_count() != 29 || read_twin() != read_earlier()) return 1;\n\
           return read_twin();\n\
         }\n",
    );
    t.run("gcc", &["-c", "-O1", "-fno-pie", "main.c", "-o", "main.o"]);
    let earlier = ["-no-pie", "main.o", "./earlier.so", "./names.so"];
    assert_eq!(results(&t, &earlier, "twin"), [(42, false), (29, true), (42, false), (42, false)]);
    let later = ["-no-pie", "main.o", "./names.so", "./earlier.so"];
    // GNU ld does not export the other strong names of a copy (see compatibility.md).
    assert_eq!(results(&t, &later, "twin")[1..], [(29, true); 3]);
}

/// `-u _end` demands the name, so LLD defines and exports it even if no input
/// refers to it: `dlsym` finds it. Bald's LLD mode dropped such a demand.
#[test]
fn an_undefined_option_exports_the_image_bounds_it_names() {
    skip_unless!(elf_x86_64_host() && have(&["gcc"]));
    let t = GccLinks::new();
    let source = "#define _GNU_SOURCE\n#include <dlfcn.h>\n\
                  int main(void) { return !!dlsym(RTLD_DEFAULT, \"_end\") + 2 * !!dlsym(RTLD_DEFAULT, \"etext\"); }\n";
    let main = t.obj("main", source, &[]);
    // GNU ld always exports `_end` with `-E`.
    for (roots, status) in [(&["-Wl,-u,_end", "-Wl,-u,etext"][..], [3; 4]), (&[], [1, 0, 1, 0])] {
        let link = [&[main.as_str(), "-rdynamic"], roots].concat();
        let exported = status.map(|status| (status, status != 0));
        assert_eq!(results(&t, &link, "_end"), exported, "{roots:?}");
    }
}
