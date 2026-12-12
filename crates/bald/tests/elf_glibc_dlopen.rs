//! DSO lookup scopes, filters, and lifetime rules from glibc's elf tests.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, file: &str, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(file);
    output_ok(
        with_bald("cc", t)
            .arg("-Wl,--no-as-needed")
            .args(objects)
            .args(flags)
            .args(["-Wl,-rpath,$ORIGIN", "-Wl,-z,lazy"])
            .current_dir(t.dir.path())
            .arg("-o")
            .arg(&image),
        &format!("link {file}"),
    );
    image
}

fn module(t: &mut TestDir, file: &str, source: &str, deps: &[&Path], flags: &[&str]) -> PathBuf {
    let object = t.obj(&format!("{file}.c"), source, &["-fPIC"]);
    let mut inputs = vec![object.as_path()];
    inputs.extend_from_slice(deps);
    let mut args = vec!["-shared"];
    let soname = format!("-Wl,-soname,{file}");
    args.push(&soname);
    args.extend_from_slice(flags);
    link(t, file, &inputs, &args)
}

fn build_program(t: &mut TestDir, source: &str, deps: &[&Path]) -> PathBuf {
    let source = format!("#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\n{source}");
    let object = t.obj("program.c", &source, &["-fPIE"]);
    let mut inputs = vec![object.as_path()];
    inputs.extend_from_slice(deps);
    link(t, "program", &inputs, &["-pie", "-ldl", "-rdynamic"])
}

fn check(image: &Path, expected: &str) {
    assert_eq!(run(image), expected);
}

fn run(image: &Path) -> String {
    let out = output_ok(
        Command::new(image).env_remove("LD_LIBRARY_PATH").env_remove("LD_BIND_NOW"),
        &format!("run {}", image.display()),
    );
    String::from_utf8(out.stdout).unwrap()
}

fn filter_case(auxiliary: bool, dlopened: bool) {
    let mut t = TestDir::new();
    module(&mut t, "implementation.so", "int selected(void) {return 42;}", &[], &[]);
    let option = if auxiliary { "-Wl,--auxiliary=implementation.so" } else { "-Wl,--filter=implementation.so" };
    let filter = module(
        &mut t,
        "filter.so",
        "int selected(void) {return 7;} int only_auxiliary(void) {return 24;}",
        &[],
        &[option],
    );
    let tags = readelf_stdout(&["-Wd"], &filter);
    let key = if auxiliary { "(AUXILIARY)" } else { "(FILTER)" };
    assert!(tags.lines().any(|line| line.contains(key) && line.ends_with("[implementation.so]")), "{tags}");
    let (header, mut source) = if dlopened {
        (
            "",
            String::from(
                r#"
int main(void) {
    void *h = dlopen("filter.so", RTLD_LAZY);
    if (!h) {fputs(dlerror(), stderr);return 1;}
    int (*selected)(void) = dlsym(h, "selected");
    if (!selected) return 2;
    printf("%d\n", selected());
"#,
            ),
        )
    } else {
        (
            "int selected(void); int only_auxiliary(void);\n",
            String::from("int main(void) { printf(\"%d\\n\", selected());\n"),
        )
    };
    if auxiliary {
        if dlopened {
            source.push_str(
                "int (*only_auxiliary)(void) = dlsym(h, \"only_auxiliary\"); if (!only_auxiliary) return 3;\n",
            );
        }
        source.push_str("printf(\"%d\\n\", only_auxiliary());\n");
    }
    source.push_str(if dlopened { "return dlclose(h); }" } else { "return 0; }" });
    let deps = if dlopened { &[][..] } else { &[filter.as_path()][..] };
    let exe = build_program(&mut t, &(header.to_owned() + &source), deps);
    check(&exe, if auxiliary { "42\n24\n" } else { "42\n" });
}

#[test]
fn filter() {
    filter_case(false, false);
}

#[test]
fn tst_filterobj() {
    filter_case(false, false);
}

#[test]
fn tst_filterobj_dlopen() {
    filter_case(false, true);
}

#[test]
fn tst_auxobj() {
    filter_case(true, false);
}

#[test]
fn tst_auxobj_dlopen() {
    filter_case(true, true);
}

fn nodlopen_case(dependency: bool) {
    let mut t = TestDir::new();
    let blocked = module(&mut t, "blocked.so", "int data = 42;", &[], &["-Wl,-z,nodlopen"]);
    let tag = readelf_stdout(&["-Wd"], &blocked);
    assert!(tag.lines().any(|line| line.contains("(FLAGS_1)") && line.contains("NOOPEN")), "{tag}");
    let mut filename = "blocked.so";
    if dependency {
        filename = "wrapper.so";
        module(&mut t, filename, "extern int data; int value(void) { return data; }", &[&blocked], &[]);
    }
    let source = format!(
        "int main(void) {{\n\
         void *h = dlopen(\"{filename}\", RTLD_LAZY);\n\
         if (h) {{ dlclose(h); return 1; }}\n\
         const char *message = dlerror(); if (!message) return 2;\n\
         puts(message); return 0; }}"
    );
    let exe = build_program(&mut t, &source, &[]);
    let message = run(&exe);
    assert!(message.ends_with("blocked.so: shared object cannot be dlopen()ed\n"), "{message}");
}

#[test]
fn nodlopen() {
    nodlopen_case(false);
}

#[test]
fn nodlopen2() {
    nodlopen_case(true);
}

fn noload_case(linked: bool) {
    let mut t = TestDir::new();
    let linked_dso = module(&mut t, "linked.so", "int linked_value(void) {return 42;}", &[], &[]);
    module(&mut t, "target.so", "int value(void) {return 42;}", &[], &[]);
    let source = r#"
#ifdef LINKED
int linked_value(void);
#endif
int main(void) {
    const int query = RTLD_LAZY | RTLD_NOLOAD;
#ifdef LINKED
    if (linked_value() != 42) return 1;
    void *startup = dlopen("linked.so", query);
    if (!startup || dlclose(startup)) return 2;
#else
    if (dlopen("target.so", query | RTLD_NODELETE)) return 3;
#endif
    if (dlopen("target.so", query)) return 4;
    void *loaded = dlopen("target.so", RTLD_LAZY);
    if (!loaded) return 5;
    void *again = dlopen("target.so", query);
    if (loaded != again || dlclose(again) || dlclose(loaded)) return 6;
    return dlopen("target.so", query) != 0;
}
"#;
    let exe = if linked {
        build_program(&mut t, &format!("#define LINKED\n{source}"), &[&linked_dso])
    } else {
        build_program(&mut t, source, &[])
    };
    check(&exe, "");
}

#[test]
fn noload() {
    noload_case(true);
}

#[test]
fn tst_noload() {
    noload_case(false);
}

fn check_nodelete(opened: bool) {
    let mut t = TestDir::new();
    let source = r#"
#include <stdio.h>
int marker = 9;
static __attribute__((destructor)) void finish(void) { puts("fini"); }
"#;
    module(&mut t, "link-pinned.so", source, &[], &["-Wl,-z,nodelete"]);
    module(&mut t, "open-pinned.so", source, &[], &[]);
    let leaf = module(&mut t, "leaf.so", source, &[], &["-Wl,-z,nodelete"]);
    module(&mut t, "parent.so", "extern int marker; int *address(void) {return &marker;}", &[&leaf], &[]);
    let source = r#"
static int test(const char *name, const char *pinned, int opt, int promote) {
    void *handle = dlopen(name, RTLD_LAZY | opt);
    if (!handle) return 1;
    if (promote) {
        void *other = dlopen(name, RTLD_LAZY | RTLD_NODELETE);
        if (!other || other != handle || dlclose(other)) return 2;
    }
    int *marker = dlsym(handle, "marker");
    if (!marker || *marker != 9) return 3;
    *marker = 42;
    if (dlclose(handle)) return 4;
    // A query first proves that the object remains mapped. Check the
    // data through the query's owning handle so it cannot be stale.
    void *query = dlopen(pinned, RTLD_LAZY | RTLD_NOLOAD);
    if (!query) return 5;
    int *again = dlsym(query, "marker");
    if (!again || again != marker || *again != 42) return 6;
    if (dlclose(query)) return 7;
    puts("still mapped");
    return 0;
}
int main(void) {
#ifdef PROMOTE
    return test("open-pinned.so", "open-pinned.so", 0, 1);
#else
    int status = test("link-pinned.so", "link-pinned.so", 0, 0);
    if (!status) status = test("open-pinned.so", "open-pinned.so", RTLD_NODELETE, 0);
    if (!status) status = test("parent.so", "leaf.so", 0, 0);
    return status;
#endif
}
"#;
    let source = if opened { format!("#define PROMOTE\n{source}") } else { source.to_owned() };
    let exe = build_program(&mut t, &source, &[]);
    let expected =
        if opened { "still mapped\nfini\n" } else { "still mapped\nstill mapped\nstill mapped\nfini\nfini\nfini\n" };
    check(&exe, expected);
}

#[test]
fn nodelete() {
    check_nodelete(false);
}

#[test]
fn tst_nodelete_opened() {
    check_nodelete(true);
}

fn shared_dependency(close_first: bool) {
    let mut t = TestDir::new();
    let leaf = module(&mut t, "leaf.so", "int baz(void); int bar(void) {return 32 + baz();}", &[], &[]);
    module(&mut t, "left.so", "int bar(void); int left(void) {return 10 + bar();}", &[&leaf], &[]);
    module(
        &mut t,
        "right.so",
        "int bar(void); int right(void) {return 10 + bar();} int baz(void) {return -42;}",
        &[&leaf],
        &[],
    );
    let source = format!(
        r#"
int main(void) {{
    void *left = dlopen("left.so", RTLD_LAZY);
    void *right = dlopen("right.so", RTLD_LAZY);
    if (!left || !right) return 1;
    if ({close_first} && dlclose(left)) return 2;
    int (*test)(void) = {close_first} ? dlsym(right, "right") : dlsym(left, "left");
    if (!test) return 3;
    printf("%d\n", test());
    if ((!{close_first} && dlclose(left)) || dlclose(right)) return 4;
    return 0;
}}
"#,
        close_first = u8::from(close_first)
    );
    let exe = build_program(&mut t, &source, &[]);
    check(&exe, "0\n");
}

#[test]
fn dblload() {
    shared_dependency(false);
}

#[test]
fn dblunload() {
    shared_dependency(true);
}

#[test]
fn lateglobal() {
    let mut t = TestDir::new();
    module(&mut t, "provider.so", "int supplied(void) {return 42;}", &[], &[]);
    module(
        &mut t,
        "requester.so",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int supplied(void);
int calc(void) {
    void *promoted = dlopen("provider.so", RTLD_LAZY | RTLD_GLOBAL);
    if (!promoted) return -1;
    int value = supplied();
    dlclose(promoted);
    return value;
}
"#,
        &[],
        &[],
    );
    let exe = build_program(
        &mut t,
        r#"
int main(void) {
    void *local = dlopen("provider.so", RTLD_LAZY);
    if (!local || dlsym(RTLD_DEFAULT, "supplied")) return 1;
    void *requester = dlopen("requester.so", RTLD_LAZY);
    if (!requester) return 2;
    int (*calc)(void) = dlsym(requester, "calc");
    if (!calc) return 3;
    printf("%d\n", calc());
    return dlclose(requester) || dlclose(local);
}
"#,
        &[],
    );
    check(&exe, "42\n");
}

#[test]
fn next() {
    let mut t = TestDir::new();
    let target = module(&mut t, "target.so", "int next_test(void) {return 42;}", &[], &[]);
    let caller = module(
        &mut t,
        "caller.so",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int next_test(void) {
    int (*next)(void) = dlsym(RTLD_NEXT, "next_test");
    return next ? next() : -1;
}
int missing_next(void) {
    void *address = dlsym(RTLD_NEXT, "missing_next");
    return !address && dlerror();
}
"#,
        &[],
        &[],
    );
    let exe = build_program(
        &mut t,
        "int next_test(void), missing_next(void);\nint main(void) {printf(\"%d %d\\n\", next_test(), missing_next());}",
        &[&caller, &target],
    );
    check(&exe, "42 1\n");
}

#[test]
fn tst_next_ver() {
    let mut t = TestDir::new();
    std::fs::write(t.path("versions.map"), "v1 {}; v2 {} v1; v3 { global: scoped_value; } v2;").unwrap();
    let versioned = module(
        &mut t,
        "versions.so",
        r#"
int one(void) {return 1;}
int two(void) {return 2;}
int three(void) {return 3;}
asm(".symver one,scoped_value@v1");
asm(".symver two,scoped_value@v2");
asm(".symver three,scoped_value@@v3");
"#,
        &[],
        &["-Wl,--version-script=versions.map"],
    );
    let exe = build_program(
        &mut t,
        r#"
int scoped_value(void);
int main(void) {
    int (*normal)(void) = dlsym(RTLD_DEFAULT, "scoped_value");
    int (*next)(void) = dlsym(RTLD_NEXT, "scoped_value");
    if (!normal || !next) return 1;
    printf("%d %d %d\n", normal(), next(), scoped_value());
}
"#,
        &[&versioned],
    );
    check(&exe, "3 3 3\n");
}

#[test]
fn resolvfail() {
    let mut t = TestDir::new();
    module(&mut t, "one.so", "int present(void) {return 42;}", &[], &[]);
    let exe = build_program(
        &mut t,
        r#"
int main(void) {
    void *mod = dlopen("one.so", RTLD_LAZY);
    if (!mod || dlsym(mod, "does not exist")) return 1;
    const char *message = dlerror();
    if (!message) return 2;
    puts(message);
    if (dlerror()) return 3;
    return dlclose(mod);
}
"#,
        &[],
    );
    let message = run(&exe);
    assert!(message.ends_with("one.so: undefined symbol: does not exist\n"), "{message}");
}

const NAMESPACE_MODULE: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
static int constructors;
static __attribute__((constructor)) void construct(void) { ++constructors; }
int namespace_check(Lmid_t expected) {
    Lmid_t actual = -1;
    void *libc = dlopen("libc.so.6", RTLD_LAZY | RTLD_NOLOAD);
    if (!libc || dlinfo(libc, RTLD_DI_LMID, &actual)) return 1;
    if (dlclose(libc)) return 2;
    return actual != expected || constructors != 1;
}
"#;

#[test]
fn tst_dlmopen1() {
    let mut t = TestDir::new();
    module(&mut t, "namespace.so", NAMESPACE_MODULE, &[], &[]);
    let exe = build_program(
        &mut t,
        r#"
int main(void) {
    Lmid_t initial = -1, separate = -1;
    void *libc = dlopen("libc.so.6", RTLD_LAZY | RTLD_NOLOAD);
    if (!libc || dlinfo(libc, RTLD_DI_LMID, &initial) || dlclose(libc)) return 1;
    void *lib = dlmopen(LM_ID_NEWLM, "$ORIGIN/namespace.so", RTLD_LAZY);
    if (!lib || dlinfo(lib, RTLD_DI_LMID, &separate)) return 2;
    int (*namespace_check)(Lmid_t) = dlsym(lib, "namespace_check");
    if (!namespace_check || namespace_check(separate)) return 3;
    printf("%d %d\n", initial == LM_ID_BASE, separate > LM_ID_BASE);
    return dlclose(lib);
}
"#,
        &[],
    );
    check(&exe, "1 1\n");
}

#[test]
fn tst_dlmopen2() {
    let mut t = TestDir::new();
    module(&mut t, "namespace.so", NAMESPACE_MODULE, &[], &[]);
    let exe = build_program(
        &mut t,
        r#"
int main(void) {
    for (int round = 0; round < 10; ++round) {
        void *handles[15];
        unsigned used = 1;
        for (int j = 0; j < 15; ++j) {
            handles[j] = dlmopen(LM_ID_NEWLM, "$ORIGIN/namespace.so", RTLD_LAZY);
            Lmid_t id;
            if (!handles[j] || dlinfo(handles[j], RTLD_DI_LMID, &id)) {
                fprintf(stderr, "round %d namespace %d: %s\n", round, j, dlerror());
                return 1;
            }
            if (id < 1 || id > 15 || (used & (1u << id))) return 2;
            used |= 1u << id;
        }
        if (used != 0xffff) return 3;
        for (int j = 0; j < 15; ++j)
            if (dlclose(handles[j])) return 4;
    }
    return 0;
}
"#,
        &[],
    );
    // Each namespace loads libc. Reserve enough static TLS for hosts that
    // retain some TLS slots between rounds so this tests namespace reuse.
    Command::new(exe)
        .env("GLIBC_TUNABLES", "glibc.rtld.nns=16:glibc.rtld.optional_static_tls=32768")
        .checked_as("open and reclaim all 15 non-base namespaces over ten rounds");
}

#[test]
fn tst_dlmopen3() {
    let mut t = TestDir::new();
    let source = format!(
        "{NAMESPACE_MODULE}\n#include <unistd.h>\n\
         static __attribute__((destructor)) void finish(void) {{ write(1, \"fini\\n\", 5); }}"
    );
    module(&mut t, "namespace.so", &source, &[], &[]);
    let exe = build_program(
        &mut t,
        "int main(void) { return dlmopen(LM_ID_NEWLM, \"$ORIGIN/namespace.so\", RTLD_LAZY) == 0; }",
        &[],
    );
    check(&exe, "fini\n");
}

fn namespace_debug(mode: &str) {
    let mut t = TestDir::new();
    module(&mut t, "namespace.so", NAMESPACE_MODULE, &[], &[]);
    let main = t.obj(
        "debug.c",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    struct r_debug_extended *debug = NULL;
    for (ElfW(Dyn) *tag = _DYNAMIC; tag->d_tag != DT_NULL; ++tag)
        if (tag->d_tag == DT_DEBUG) debug = (void *)tag->d_un.d_ptr;
    if (!debug || debug->r_next || debug->base.r_version != 1) return 1;
#ifdef CHECK_PIC
    if (&_r_debug != &debug->base) return 2;
#endif
#ifdef CHECK_NONPIC
    if (_r_debug.r_version != 1) return 3;
#endif
    void *h = dlmopen(LM_ID_NEWLM, "$ORIGIN/namespace.so", RTLD_LAZY);
    if (!h) return 4;
    struct r_debug_extended *next = debug->r_next;
    if (debug->base.r_version != 2 || !next || next->r_next || !next->base.r_map) return 5;
    if (strcmp(basename(next->base.r_map->l_name), "namespace.so")) return 6;
#ifdef CHECK_NONPIC
    if (&_r_debug != &debug->base &&
        (_r_debug.r_version != 1 || _r_debug.r_map != debug->base.r_map ||
         _r_debug.r_brk != debug->base.r_brk || _r_debug.r_state != debug->base.r_state ||
         _r_debug.r_ldbase != debug->base.r_ldbase)) return 7;
#endif
    return dlclose(h);
}
"#,
        match mode {
            "pic" => &["-fPIC", "-DCHECK_PIC"],
            "nonpic" => &["-fno-pie", "-DCHECK_NONPIC"],
            _ => &["-fPIE"],
        },
    );
    let exe = link(&t, "namespace-debug", &[&main], &[if mode == "nonpic" { "-no-pie" } else { "-pie" }, "-ldl"]);
    check(&exe, "");
}

#[test]
fn tst_dlmopen4() {
    namespace_debug("default");
}

#[test]
fn tst_dlmopen4_pic() {
    namespace_debug("pic");
}

#[test]
fn tst_dlmopen4_nonpic() {
    // glibc 2.41 behaviour: a GNU ld 2.44 link fails it alike on glibc 2.39.
    skip_unless!(bald_test_support_dynamic::loader_probe::glibc_at_least(2, 41));
    namespace_debug("nonpic");
}

#[test]
fn tst_dlopen_constructor_null() {
    let mut t = TestDir::new();
    let first = module(
        &mut t,
        "first.so",
        r#"
#include <dlfcn.h>
#include <stdlib.h>
int first_status;
static __attribute__((constructor)) void construct(void) {
    void *self = dlopen(NULL, RTLD_LAZY);
    if (!self || dlsym(self, "malloc") != malloc || dlclose(self)) abort();
    if (getenv("BALD_GLIBC_CONSTRUCTOR")) abort();
    first_status = 1;
}
"#,
        &[],
        &[],
    );
    let second = module(
        &mut t,
        "second.so",
        r#"
#include <stdlib.h>
extern int first_status;
int second_status;
static __attribute__((constructor)) void construct(void) {
    if (first_status != 1 || second_status) abort();
    if (setenv("BALD_GLIBC_CONSTRUCTOR", "constructed", 1)) abort();
    second_status = 1;
}
"#,
        &[&first],
        &[],
    );
    let exe = build_program(
        &mut t,
        r#"
#include <stdlib.h>
extern int first_status, second_status;
int main(void) {
    const char *state = getenv("BALD_GLIBC_CONSTRUCTOR");
    if (!state) return 1;
    printf("%d %d %s\n", first_status, second_status, state);
    return 0;
}
"#,
        &[&first, &second],
    );
    let out = Command::new(exe)
        .env_remove("BALD_GLIBC_CONSTRUCTOR")
        .checked_as("run constructors with a nested null-path dlopen");
    assert_eq!(out.stdout, b"1 1 constructed\n");
}

#[test]
fn tst_deep1() {
    let mut t = TestDir::new();
    let startup = module(&mut t, "startup.so", "int foo(void) {return 1;} int baz(void) {return 20;}", &[], &[]);
    let leaf = module(
        &mut t,
        "leaf.so",
        "int back(void); int baz(void) {return back();} int xyzzy(void) {return 0;}",
        &[],
        &[],
    );
    module(
        &mut t,
        "parent.so",
        "int baz(void), xyzzy(void); int bar(void) {return baz() + xyzzy();} int back(void) {return -1;}",
        &[&leaf],
        &[],
    );
    let exe = build_program(
        &mut t,
        r#"
int xyzzy(void) {return 21;}
int back(void) {return 1;}
int foo(void);
int main(void) {
    void *handle = dlopen("$ORIGIN/parent.so", RTLD_LAZY | RTLD_DEEPBIND);
    if (!handle) return 1;
    int (*bar)(void) = dlsym(handle, "bar");
    if (!bar) return 2;
    printf("%d %d\n", foo(), bar());
    return dlclose(handle);
}
"#,
        &[&startup],
    );
    check(&exe, "1 -1\n");
}

#[test]
fn global() {
    let mut t = TestDir::new();
    let leaf = module(&mut t, "leaf.so", "int public_leaf(void) {return 5;}", &[], &[]);
    module(&mut t, "promoted.so", "int public_leaf(void); int exported(void) {return public_leaf();}", &[&leaf], &[]);
    let caller = module(
        &mut t,
        "caller.so",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int caller(void) {
    if (dlsym(RTLD_DEFAULT, "public_leaf")) return -1;
    void *promoted = dlopen("promoted.so", RTLD_LAZY | RTLD_GLOBAL);
    if (!promoted) return -2;
    int (*function)(void) = dlsym(RTLD_DEFAULT, "public_leaf");
    return function ? function() : -3;
}
"#,
        &[],
        &[],
    );
    let exe = build_program(&mut t, "int caller(void); int main(void) {printf(\"%d\\n\", caller());}", &[&caller]);
    check(&exe, "5\n");
}

#[test]
fn multiload() {
    let mut t = TestDir::new();
    module(
        &mut t,
        "one.so",
        r#"
#include <stdio.h>
static __attribute__((constructor)) void init(void) { puts("init"); }
static __attribute__((destructor)) void fini(void) { puts("fini"); }
"#,
        &[],
        &[],
    );
    let exe = build_program(
        &mut t,
        r#"
int main(int argc, char **argv) {
    if (argc != 5) return 1;
    void *handles[4];
    for (int i = 0; i < 4; ++i) {
        handles[i] = dlopen(argv[i+1], RTLD_NOW);
        if (!handles[i] || handles[i] != handles[0]) return 2;
    }
    for (int i = 0; i < 4; ++i)
        if (dlclose(handles[i])) return 3;
    return 0;
}
"#,
        &[],
    );
    let root = t.dir.path();
    let directory = root.file_name().unwrap();
    let relative_parent = Path::new("..").join(directory).join("one.so");
    let absolute_parent = root.join(&relative_parent);
    let out = Command::new(exe)
        .current_dir(root)
        .arg("./one.so")
        .arg(relative_parent)
        .arg(root.join("one.so"))
        .arg(absolute_parent)
        .checked_as("open one DSO under four path spellings");
    assert_eq!(out.stdout, b"init\nfini\n");
}

#[test]
fn tst_dlmodcount() {
    let mut t = TestDir::new();
    module(&mut t, "one.so", "int one(void) { return 1; }", &[], &[]);
    module(&mut t, "two.so", "int two(void) { return 2; }", &[], &[]);
    let exe = build_program(
        &mut t,
        r#"
#include <link.h>
#include <stddef.h>
#include <stdlib.h>
struct counts { unsigned long long adds, subs; };
static int snapshot(struct dl_phdr_info *info, size_t size, void *data) {
    if (size < offsetof(struct dl_phdr_info, dlpi_subs) + sizeof(info->dlpi_subs)) abort();
    struct counts *counts = data;
    counts->adds = info->dlpi_adds;
    counts->subs = info->dlpi_subs;
    return 1;
}
static void record(void) {
    struct counts counts;
    if (dl_iterate_phdr(snapshot, &counts) != 1) abort();
    printf("%llu %llu\n", counts.adds, counts.subs);
}
int main(void) {
    record();
    void *one = dlopen("one.so", RTLD_LAZY);
    if (!one) return 1;
    record();
    void *two = dlopen("two.so", RTLD_LAZY);
    if (!two) return 2;
    record();
    if (dlclose(one)) return 3;
    record();
    if (dlclose(two)) return 4;
    record();
    return 0;
}
"#,
        &[],
    );
    let trace = run(&exe);
    let counters = trace.split_whitespace().map(|word| word.parse::<u64>().unwrap()).collect::<Vec<_>>();
    let [a0, s0, a1, s1, a2, s2, a3, s3, a4, s4] = counters[..] else { panic!("{trace}") };
    assert_eq!([a1 - a0, a2 - a1, a3 - a2, a4 - a3], [1, 1, 0, 0], "{trace}");
    assert_eq!([s1 - s0, s2 - s1, s3 - s2, s4 - s3], [0, 0, 1, 1], "{trace}");
}

#[test]
fn tst_dl_iter_static() {
    skip_unless!(
        bald_test_support_base::elf_libc::glibc_static_available(),
        "skipping static dl_iterate_phdr: static glibc development files unavailable"
    );
    let mut t = TestDir::new();
    let object = t.obj(
        "main.c",
        r#"
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
static int callback(struct dl_phdr_info *info, size_t size, void *data) {
    if (!info->dlpi_name[0]) ++*(int *)data;
    return 0;
}
int main(void) {
    int count = 0;
    int status = dl_iterate_phdr(callback, &count);
    printf("%d %d\n", status, count);
}
"#,
        &["-fno-pie"],
    );
    let exe = link(&t, "static-iterate", &[&object], &["-static", "-no-pie"]);
    check(&exe, "0 1\n");
}

#[test]
fn initfirst() {
    let mut t = TestDir::new();
    module(&mut t, "first.so", "#include <errno.h>\nvoid set_errno(void) { errno = 0; }", &[], &[]);
    let exe = build_program(
        &mut t,
        r#"
#include <errno.h>
int main(void) {
    void *lib = dlopen("first.so", RTLD_LAZY);
    if (!lib) return 1;
    void (*set_errno)(void) = dlsym(lib, "set_errno");
    if (!set_errno) return 2;
    errno = EINVAL;
    set_errno();
    printf("%d\n", errno);
    return dlclose(lib);
}
"#,
        &[],
    );
    check(&exe, "0\n");
}

fn traced_module(t: &mut TestDir, file: &str, init: &str, fini: &str, other: &str, deps: &[&Path]) -> PathBuf {
    let source = format!(
        "#include <stdio.h>\n\
         static __attribute__((constructor)) void on_load(void) {{ fputs(\"{init}\", stdout); }}\n\
         static __attribute__((destructor)) void on_unload(void) {{ fputs(\"{fini}\", stdout); }}\n{other}"
    );
    module(t, file, &source, deps, &[])
}

#[test]
fn order() {
    let mut t = TestDir::new();
    let d3 = traced_module(&mut t, "dep3.so", "0", "9\\n", "int dep3(void) {return 42;}", &[]);
    let d4 = traced_module(&mut t, "dep4.so", "1", "8", "int dep3(void); int dep4(void) {return dep3();}", &[&d3]);
    let d2 = traced_module(
        &mut t,
        "dep2.so",
        "2",
        "7",
        "int dep3(void), dep4(void); int dep2(void) {return dep3() - dep4();}",
        &[&d3, &d4],
    );
    let d1 = traced_module(
        &mut t,
        "dep1.so",
        "3",
        "6",
        "int dep2(void), dep4(void); int dep1(void) {return dep4() - dep2();}",
        &[&d2, &d4],
    );
    let exe = build_program(
        &mut t,
        "int dep1(void);\n\
         static __attribute__((constructor)) void init(void) { putchar('4'); }\n\
         static __attribute__((destructor)) void fini(void) { putchar('5'); }\n\
         int main(void) {return dep1() != 42;}",
        &[&d4, &d3, &d2, &d1],
    );
    check(&exe, "0123456789\n");
}

#[test]
fn order2() {
    let mut t = TestDir::new();
    let d3 = traced_module(&mut t, "dep3.so", "", "4", "int bar(void) {return 1;}", &[]);
    let d4 = traced_module(&mut t, "dep4.so", "", "3", "int bar(void); int foo(void) {return 42 + bar();}", &[&d3]);
    traced_module(&mut t, "dep1.so", "", "1", "", &[&d4]);
    traced_module(
        &mut t,
        "dep2.so",
        "",
        "2",
        "#include <stdlib.h>\nint foo(void), bar(void);\n\
         static __attribute__((constructor)) void bind(void) { if (foo() - bar() != 42) abort(); }",
        &[&d3],
    );
    let exe = build_program(
        &mut t,
        r#"
static __attribute__((destructor)) void finish(void) { puts("5"); }
int main(void) {
    void *first = dlopen("$ORIGIN/dep1.so", RTLD_LAZY | RTLD_GLOBAL);
    if (!first) return 1;
    void *second = dlopen("$ORIGIN/dep2.so", RTLD_LAZY);
    if (!second) return 2;
    return dlclose(first) || dlclose(second);
}
"#,
        &[],
    );
    check(&exe, "12345\n");
}

#[test]
fn tst_initorder() {
    let mut t = TestDir::new();
    let a1 = traced_module(&mut t, "a1.so", "start_a1\\n", "finish_a1\\n", "", &[]);
    let a2 = traced_module(&mut t, "a2.so", "start_a2\\n", "finish_a2\\n", "", &[&a1]);
    let b1 = traced_module(&mut t, "b1.so", "start_b1\\n", "finish_b1\\n", "", &[]);
    let b2 = traced_module(&mut t, "b2.so", "start_b2\\n", "finish_b2\\n", "", &[&b1, &a2]);
    let a3 = traced_module(&mut t, "a3.so", "start_a3\\n", "finish_a3\\n", "", &[&b2, &b1]);
    let a4 = traced_module(&mut t, "a4.so", "start_a4\\n", "finish_a4\\n", "", &[&a3]);
    let exe = build_program(&mut t, "int main(void) { puts(\"main\"); }", &[&a4, &a1, &b2]);
    check(
        &exe,
        "start_a1\nstart_a2\nstart_b1\nstart_b2\nstart_a3\nstart_a4\nmain\nfinish_a4\nfinish_a3\nfinish_b2\nfinish_b1\nfinish_a2\nfinish_a1\n",
    );
}

#[test]
fn tst_initorder2() {
    let mut t = TestDir::new();
    let d = traced_module(&mut t, "d.so", "init: d\\n", "fini: d\\n", "", &[]);
    let c = traced_module(&mut t, "c.so", "init: c\\n", "fini: c\\n", "", &[&d]);
    let b = traced_module(&mut t, "b.so", "init: b\\n", "fini: b\\n", "", &[&c]);
    let a = traced_module(&mut t, "a.so", "init: a\\n", "fini: a\\n", "", &[&b]);
    let exe = build_program(&mut t, "int main(void) { puts(\"main\"); }", &[&a, &d, &c]);
    check(&exe, "init: d\ninit: c\ninit: b\ninit: a\nmain\nfini: a\nfini: b\nfini: c\nfini: d\n");
}

fn local_lookup(use_origin: bool) {
    let mut t = TestDir::new();
    for (file, increment) in [("left.so", 22), ("right.so", 52)] {
        module(&mut t, file, &format!("int foo(int); int query(int n) {{ return foo(n) + {increment}; }}"), &[], &[]);
    }
    let paths = if use_origin { "one(\"${ORIGIN}/left.so\");" } else { "one(\"left.so\"); one(\"right.so\");" };
    let exe = build_program(
        &mut t,
        &format!(
            r#"
#include <stdlib.h>
int foo(int value) {{ return value + 10; }}
static void one(const char *path) {{
    void *handle = dlopen(path, RTLD_LAZY);
    if (!handle) {{ fputs(dlerror(), stderr); abort(); }}
    int (*query)(int) = dlsym(handle, "query");
    if (!query) abort();
    printf("%d\n", query(10));
    if (dlclose(handle)) abort();
}}
int main(void) {{ {paths} return 0; }}
"#
        ),
        &[],
    );
    check(&exe, if use_origin { "42\n" } else { "42\n72\n" });
}

#[test]
fn origtest() {
    local_lookup(true);
}

#[test]
fn restest1() {
    local_lookup(false);
}

#[test]
fn restest2() {
    let mut t = TestDir::new();
    let exe = build_program(
        &mut t,
        r#"
#include <stdlib.h>
#include <unistd.h>
static pid_t real_pid;
pid_t getpid(void) {
    pid_t (*next)(void) = dlsym(RTLD_NEXT, "getpid");
    if (!next) abort();
    real_pid = next();
    return real_pid + 26;
}
int main(void) {
    pid_t (*lookup)(void) = dlsym(RTLD_DEFAULT, "getpid");
    if (!lookup || lookup != getpid) return 1;
    pid_t observed = lookup();
    printf("%d %d\n", real_pid > 0, observed - real_pid);
    return 0;
}
"#,
        &[],
    );
    check(&exe, "1 26\n");
}

#[test]
fn constload1() {
    let mut t = TestDir::new();
    module(&mut t, "inner.so", "int outer_value(void); int inner_value(void) {return outer_value() - 21;}", &[], &[]);
    let outer = r#"
#include <dlfcn.h>
#include <stdlib.h>
#include <stdio.h>
static void *inner;
int inner_value(void);
int outer_value(void) { return -21; }
int query(void) { return 42 + inner_value(); }
static __attribute__((constructor)) void init(void) {
    inner = dlopen("inner.so", RTLD_GLOBAL | RTLD_LAZY);
    if (!inner) abort();
    puts("loaded");
}
static __attribute__((destructor)) void fini(void) {
    if (dlclose(inner)) abort();
    puts("closed");
}
"#;
    module(&mut t, "outer.so", outer, &[], &[]);
    let exe = build_program(
        &mut t,
        r#"
int main(void) {
    void *h = dlopen("outer.so", RTLD_GLOBAL | RTLD_LAZY);
    if (!h) return 1;
    int (*query)(void) = dlsym(h, "query");
    if (!query) return 2;
    printf("%d\n", query());
    return dlclose(h);
}
"#,
        &[],
    );
    check(&exe, "loaded\n0\nclosed\n");
}

#[test]
fn unload6() {
    let mut t = TestDir::new();
    for (file, dependency) in [("two.so", "three.so"), ("three.so", "one.so")] {
        module(
            &mut t,
            file,
            &format!(
                r#"
#include <dlfcn.h>
#include <stdlib.h>
static void *child;
static __attribute__((constructor)) void init(void) {{
    child = dlopen("{dependency}", RTLD_LAZY);
    if (!child) abort();
}}
static __attribute__((destructor)) void fini(void) {{
    if (dlclose(child)) abort();
}}
"#
            ),
            &[],
            &[],
        );
    }
    module(
        &mut t,
        "one.so",
        r#"
#include <dlfcn.h>
int query(int n) {
    void *h = dlopen("two.so", RTLD_LAZY);
    return !h || dlclose(h) ? -1 : n + 8;
}
"#,
        &[],
        &[],
    );
    let exe = build_program(
        &mut t,
        r#"
int main(void) {
    void *h = dlopen("one.so", RTLD_LAZY);
    if (!h) return 1;
    int (*query)(int) = dlsym(h, "query");
    if (!query) return 2;
    printf("%d\n", query(16));
    return 0;
}
"#,
        &[],
    );
    check(&exe, "24\n");
}

#[test]
fn tst_dlsym_error() {
    let mut t = TestDir::new();
    let exe = build_program(
        &mut t,
        r#"
#include <string.h>
int main(void) {
    void *libc = dlopen("libc.so.6", RTLD_LAZY);
    if (!libc) return 1;
    void *scopes[] = {RTLD_DEFAULT, RTLD_NEXT, libc};
    const char *versions[] = {NULL, "NO_SUCH_VERSION", "GLIBC_PRIVATE"};
    for (int scope = 0; scope < 3; ++scope)
        for (int version = 0; version < 3; ++version) {
            char name[40];
            snprintf(name, sizeof name, "missing_symbol_%d_%d", scope, version);
            const char *ver = versions[version];
            void *symbol = ver ? dlvsym(scopes[scope], name, ver) : dlsym(scopes[scope], name);
            if (symbol) return 2;
            const char *error = dlerror();
            if (!error || !strstr(error, ": undefined symbol: ")) return 3;
            puts(strstr(error, ": undefined symbol: "));
            if (dlerror()) return 4;
        }
    return dlclose(libc);
}
"#,
        &[],
    );
    let mut expected = String::new();
    for scope in 0..3 {
        for (version, suffix) in ["", ", version NO_SUCH_VERSION", ", version GLIBC_PRIVATE"].iter().enumerate() {
            expected.push_str(&format!(": undefined symbol: missing_symbol_{scope}_{version}{suffix}\n"));
        }
    }
    check(&exe, &expected);
}

#[test]
fn tst_dlmopen_gethostbyname() {
    let mut t = TestDir::new();
    module(
        &mut t,
        "lookup.so",
        "#include <netdb.h>\n#include <nss.h>\nint lookup(void) {\n\
         if (__nss_configure_lookup(\"hosts\", \"files\")) return -1;\n\
         return gethostbyname(\"localhost\") != 0; }",
        &[],
        &[],
    );
    let exe = build_program(
        &mut t,
        r#"
int main(void) {
    void *h = dlmopen(LM_ID_NEWLM, "lookup.so", RTLD_NOW);
    if (!h) return 1;
    int (*lookup)(void) = dlsym(h, "lookup");
    if (!lookup) return 2;
    printf("%d\n", lookup());
    return dlclose(h);
}
"#,
        &[],
    );
    check(&exe, "1\n");
}

#[test]
fn tst_global2() {
    let mut t = TestDir::new();
    module(&mut t, "provider.so", "int call_me(void) { return 42; }", &[], &[]);
    let parent = module(
        &mut t,
        "parent.so",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int test(void) {
    void *provider = dlopen("provider.so", RTLD_LAZY | RTLD_GLOBAL);
    if (!provider) return -1;
    int (*call_me)(void) = dlsym(RTLD_DEFAULT, "call_me");
    int result = call_me ? call_me() : -2;
    return dlclose(provider) ? -3 : result;
}
"#,
        &[],
        &["-Wl,--enable-new-dtags"],
    );
    let main =
        t.obj("main.c", "#include <stdio.h>\nint test(void); int main(void) {printf(\"%d\\n\", test());}", &["-fPIE"]);
    let exe = link(&t, "global2", &[&main, &parent], &["-pie", "-Wl,--enable-new-dtags"]);
    for image in [&parent, &exe] {
        assert!(readelf_stdout(&["-Wd"], image).contains("(RUNPATH)"));
    }
    check(&exe, "42\n");
}
