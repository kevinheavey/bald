//! Standalone loader checks based on glibc's elf tests. The Rust harness
//! builds every executable and shared library under test with Bald.

#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::glibc::link_image;
use bald_test_support_drivers::{CheckedCommand, command_in};
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, objects: &[&Path], args: &[&str]) -> PathBuf {
    let mut command = with_bald("cc", t);
    command.current_dir(t.dir.path()).args(objects).args(args);
    link_image(t, name, &mut command, "link glibc loader fixture")
}

#[test]
fn relr_bitmaps_relocate_sparse_pointer_tables_in_pie_and_dso() {
    // Inspired by tst-relr, tst-relr-pie and tst-relr-mod2. Span multiple
    // bitmap words and include holes that must remain null.
    let mut t = TestDir::new();
    let mut source = String::from("static int a, b;\nstatic int *volatile pointers[] = {\n");
    for i in 0..230 {
        source.push_str(match i % 17 {
            0 | 1 | 7 => "0,",
            4 | 8 => "&b,",
            _ => "&a,",
        });
    }
    source.push_str(
        r#"
};
int check(void) {
    for (int i = 0; i < 230; ++i) {
        int r = i % 17;
        int *expected = (r == 0 || r == 1 || r == 7) ? 0 : (r == 4 || r == 8) ? &b : &a;
        if (pointers[i] != expected) return 1;
    }
    return 0;
}
"#,
    );
    let table = t.obj("table.c", &source, &["-O2", "-fPIC"]);
    let main = t.obj("main.c", "int check(void); int main(void) { return check(); }", &["-fPIE"]);
    let library = link(&t, "libbitmap.so", &[&table], &["-shared", "-Wl,-soname,libbitmap.so,-z,pack-relative-relocs"]);
    let dso_main = link(&t, "dso-main", &[&main, &library], &["-pie"]);
    let pie = link(&t, "bitmap-pie", &[&main, &table], &["-pie", "-Wl,-z,pack-relative-relocs"]);
    for image in [&library, &pie] {
        let tags = readelf_stdout(&["-Wd"], image);
        assert!(tags.contains("(RELR)") && tags.contains("(RELRSZ)") && tags.contains("(RELRENT)"), "{tags}");
    }
    let unpacked = link(&t, "unpacked", &[&main, &table], &["-no-pie", "-Wl,-z,nopack-relative-relocs"]);
    assert!(!readelf_stdout(&["-Wd"], &unpacked).contains("(RELR)"));
    for image in [dso_main, pie, unpacked] {
        Command::new(image).env("LD_LIBRARY_PATH", t.dir.path()).checked_as("run pointer table check");
    }
}

#[test]
fn dlvsym_resolves_a_version_whose_elf_hash_is_zero() {
    // glibc elf/tst-version-hash-zero uses this version string.
    let mut t = TestDir::new();
    t.write("versions.map", "PPPPPPPPPPPP { global: test_value; local: *; };");
    let data = t.obj("data.c", "int test_value = 42;", &["-fPIC"]);
    link(&t, "libzero.so", &[&data], &["-shared", "-Wl,--version-script=versions.map"]);
    let main = t.object(
        "version.c",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int main(void) {
    void *lib = dlopen("./libzero.so", RTLD_NOW);
    if (!lib) return 1;
    int *exact = dlvsym(lib, "test_value", "PPPPPPPPPPPP");
    if (!exact || exact != dlsym(lib, "test_value") || *exact != 42) return 2;
    dlerror();
    if (dlvsym(lib, "test_value", "OTHER_VERSION") || !dlerror()) return 3;
    return dlclose(lib);
}
"#,
    );
    let exe = link(&t, "version", &[&main], &["-ldl"]);
    command_in(exe, t.dir.path()).checked_as("check zero-hash symbol version");
}

#[test]
fn audited_dlopen_keeps_tls_descriptors_thread_local() {
    // Exercise the loader path of glibc elf/tst-audit-tlsdesc-dlopen
    // with both local and preemptible descriptor-backed TLS.
    let mut t = TestDir::new();
    let module = t.obj(
        "tls.c",
        r#"
__thread int global;
static __thread int local;
int *address_global(void) { return &global; }
int *address_local(void) { return &local; }
"#,
        &["-fPIC", "-mtls-dialect=gnu2"],
    );
    let library = link(&t, "libtls.so", &[&module], &["-shared"]);
    let relocs = readelf_stdout(&["-Wr"], &library);
    assert_eq!(relocs.matches("R_X86_64_TLSDESC ").count(), 2, "{relocs}");
    let audit = t.obj(
        "audit.c",
        r#"
#define _GNU_SOURCE
#include <link.h>
#include <unistd.h>
unsigned int la_version(unsigned int version) {
    (void)version;
    write(2, "audit active\n", 13);
    return LAV_CURRENT;
}
"#,
        &["-fPIC"],
    );
    let auditor = link(&t, "libaudit.so", &[&audit], &["-shared"]);
    let main = t.object(
        "main.c",
        r#"
#include <pthread.h>
#include <dlfcn.h>
static int *(*global_address)(void), *(*local_address)(void);
static void *worker(void *unused) {
    int *global = global_address(), *local = local_address();
    if (*global || *local || global == local) return (void *)1;
    *global = 101;
    *local = 102;
    return 0;
}
int main(void) {
    void *mod = dlopen("./libtls.so", RTLD_LAZY);
    if (!mod) return 1;
    global_address = dlsym(mod, "address_global");
    local_address = dlsym(mod, "address_local");
    if (!global_address || !local_address) return 2;
    *global_address() = 11;
    *local_address() = 12;
    pthread_t thread;
    void *result;
    if (pthread_create(&thread, 0, worker, 0) || pthread_join(thread, &result) || result) return 3;
    if (*global_address() != 11 || *local_address() != 12) return 4;
    return dlclose(mod);
}
"#,
    );
    let exe = link(&t, "tls", &[&main], &["-ldl", "-pthread"]);
    let result =
        command_in(exe, t.dir.path()).env("LD_AUDIT", auditor).checked_as("run audited TLS descriptor fixture");
    assert_eq!(result.stderr, b"audit active\n");
}

#[test]
fn dlopen_rejects_pie_and_non_pie_executables() {
    // glibc elf/tst-dlopen-self checks both paths and both ELF file types.
    let mut t = TestDir::new();
    let source = r#"
#include <dlfcn.h>
#include <stdlib.h>
#include <string.h>
static int refused(const char *path, const char *expected) {
    if (dlopen(path, RTLD_LAZY)) return 0;
    const char *message = dlerror();
    return message && strstr(message, expected);
}
int main(int argc, char **argv) {
    char *absolute = realpath(argv[0], 0);
    const char *expected = argv[1];
    int ok = absolute && refused(argv[0], expected) && refused(absolute, expected);
    free(absolute);
    return !ok;
}
"#;
    let main = t.obj("self.c", source, &["-fPIE"]);
    for (name, mode, message) in [
        ("self-pie", "-pie", "cannot dynamically load position-independent executable"),
        ("self-exec", "-no-pie", "cannot dynamically load executable"),
    ] {
        let exe = link(&t, name, &[&main], &[mode, "-ldl"]);
        command_in(format!("./{name}"), exe.parent().unwrap()).arg(message).checked_as("dlopen of executable");
    }
}

#[test]
fn dlmopen_reuses_empty_namespaces_without_sharing_dso_state() {
    // glibc elf/tst-dlmopen-twice opens and closes a DSO in fresh namespaces
    // while keeping other namespaces in use.
    let mut t = TestDir::new();
    let dep = t.obj("dep.c", "static int count = 40; int tick(void) { return ++count; }", &["-fPIC"]);
    let dep = link(&t, "libcounter.so", &[&dep], &["-shared", "-Wl,-soname,libcounter.so"]);
    let runner = t.obj("runner.c", "int tick(void); int next(void) { return tick(); }", &["-fPIC"]);
    let runner = link(&t, "librunner.so", &[&runner, &dep], &["-shared", "-Wl,-rpath,$ORIGIN"]);
    let main = t.object(
        "namespaces.c",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
int main(void) {
    void *handles[3];
    int (*next[3])(void);
    for (int i = 0; i < 3; ++i) {
        void *temporary = dlmopen(LM_ID_NEWLM, "./libcounter.so", RTLD_NOW);
        if (!temporary || dlclose(temporary)) return 1;
        handles[i] = dlmopen(LM_ID_NEWLM, "./librunner.so", RTLD_NOW);
        if (!handles[i]) return 2;
        next[i] = dlsym(handles[i], "next");
        if (!next[i] || next[i]() != 41) return 3;
    }
    for (int i = 2; i >= 0; --i) {
        if (next[i]() != 42 || dlclose(handles[i])) return 4;
    }
    return 0;
}
"#,
    );
    let exe = link(&t, "namespaces", &[&main], &["-ldl"]);
    let needed = readelf_stdout(&["-Wd"], &runner);
    assert!(needed.contains("libcounter.so") && needed.contains("$ORIGIN"), "{needed}");
    command_in(exe, t.dir.path()).checked_as("check independent loader namespaces");
}

#[test]
fn dlclose_destructor_can_lazily_bind_to_an_interposing_dso() {
    // glibc elf/tst-dlclose-lazy exercises resolution from a dependency
    // destructor after the interposing object's destructor ran. Bind the
    // interposed entry during construction, leaving its nested call lazy.
    let mut t = TestDir::new();
    let dep = t.obj(
        "dep.c",
        r#"
#include <unistd.h>
#include <stdlib.h>
void selected(int bind_late) { abort(); }
void retain_dependency(void) {}
__attribute__((constructor)) static void start(void) { selected(0); }
__attribute__((destructor)) static void finish(void) { selected(1); }
"#,
        &["-fPIC"],
    );
    let dep = link(&t, "liblate.so", &[&dep], &["-shared", "-Wl,-soname,liblate.so,-z,lazy"]);
    let relocs = readelf_stdout(&["-Wr"], &dep);
    assert!(relocs.lines().any(|line| line.contains("JUMP_SLOT") && line.contains(" selected ")), "{relocs}");
    let front = t.obj(
        "front.c",
        r#"
#include <unistd.h>
void retain_dependency(void);
__attribute__((constructor)) static void start(void) { retain_dependency(); }
__attribute__((destructor)) static void finish(void) { write(1, "front\n", 6); }
__attribute__((weak)) void late(void) { write(1, "interposed\n", 11); }
void selected(int bind_late) { if (bind_late) late(); }
"#,
        &["-fPIC"],
    );
    let front = link(&t, "libfront.so", &[&front, &dep], &["-shared", "-Wl,-rpath,$ORIGIN,-z,lazy"]);
    let relocs = readelf_stdout(&["-Wr"], &front);
    assert!(relocs.lines().any(|line| line.contains("JUMP_SLOT") && line.contains(" late ")), "{relocs}");
    let main = t.object(
        "loader.c",
        r#"
#include <dlfcn.h>
int main(void) {
    void *lib = dlopen("./libfront.so", RTLD_LAZY | RTLD_GLOBAL);
    if (!lib) return 1;
    return dlclose(lib);
}
"#,
    );
    let exe = link(&t, "dlclose", &[&main], &["-ldl"]);
    let result = command_in(exe, t.dir.path()).env_remove("LD_BIND_NOW").checked_as("run lazy destructor fixture");
    assert_eq!(result.stdout, b"front\ninterposed\n");
}

#[test]
fn dlopen_searches_the_calling_dsos_origin_path() {
    // glibc elf/tst-dlopenrpath: a caller in the executable cannot see the
    // dependency's search path, while a caller in the shared object can.
    let mut t = TestDir::new();
    std::fs::create_dir(t.path("private")).unwrap();
    let dep = t.obj("private.c", "int hidden_answer(void) { return 42; }", &["-fPIC"]);
    link(&t, "private/libhidden-fixture.so", &[&dep], &["-shared"]);
    let caller = t.obj(
        "caller.c",
        r#"
#include <dlfcn.h>
int lookup(void) {
    void *lib = dlopen("libhidden-fixture.so", RTLD_NOW);
    if (!lib) return -1;
    int (*hidden_answer)(void) = dlsym(lib, "hidden_answer");
    int answer = hidden_answer ? hidden_answer() : -2;
    return dlclose(lib) ? -3 : answer;
}
"#,
        &["-fPIC"],
    );
    let main = t.object(
        "direct.c",
        r#"
#include <dlfcn.h>
int lookup(void);
int main(void) {
    void *lib = dlopen("libhidden-fixture.so", RTLD_NOW);
    if (lib) return 1;
    return lookup() != 42;
}
"#,
    );
    for (option, tag) in [("--disable-new-dtags", "(RPATH)"), ("--enable-new-dtags", "(RUNPATH)")] {
        let dtag = format!("-Wl,{option},-rpath,$ORIGIN/private,-soname,libcaller.so");
        let runner = link(&t, "libcaller.so", &[&caller], &["-shared", "-ldl", &dtag]);
        let dynamic = readelf_stdout(&["-Wd"], &runner);
        assert!(dynamic.lines().any(|line| line.contains(tag) && line.contains("$ORIGIN/private")), "{dynamic}");
        let exe = link(&t, "direct", &[&main, &runner], &["-Wl,-rpath,$ORIGIN", "-ldl"]);
        Command::new(exe).env_remove("LD_LIBRARY_PATH").checked_as("check caller-specific dlopen search");
    }
}

#[test]
fn audit_objsearch_replacement_satisfies_a_versioned_dependency() {
    // glibc elf/tst-audit11: the loader must resolve the version need
    // against the object selected by the auditing callback.
    let mut t = TestDir::new();
    t.write("version.map", "ABI_7 { global: provide; local: *; };");
    let provider = t.obj("provider.c", "int provide(void) { return 42; }", &["-fPIC"]);
    let provider = link(
        &t,
        "libreplacement.so",
        &[&provider],
        &["-shared", "-Wl,-soname,liboriginal.so,--version-script=version.map"],
    );
    let caller = t.obj("caller.c", "int provide(void); int verify(void) { return provide() != 42; }", &["-fPIC"]);
    let caller = link(&t, "libverify.so", &[&caller, &provider], &["-shared"]);
    let versions = readelf_stdout(&["-WV"], &caller);
    assert!(versions.contains("File: liboriginal.so") && versions.contains("Name: ABI_7"), "{versions}");
    let audit = t.obj(
        "search.c",
        r#"
#define _GNU_SOURCE
#include <link.h>
#include <string.h>
unsigned int la_version(unsigned int version) { return LAV_CURRENT; }
char *la_objsearch(const char *name, uintptr_t *cookie, unsigned int flag) {
    return strcmp(name, "liboriginal.so") ? (char *) name : "$ORIGIN/libreplacement.so";
}
"#,
        &["-fPIC"],
    );
    let audit = link(&t, "libsearch.so", &[&audit], &["-shared"]);
    let main = t.object(
        "main.c",
        r#"
#include <dlfcn.h>
#include <string.h>
int main(int argc, char **argv) {
    void *lib = dlopen("$ORIGIN/libverify.so", RTLD_NOW);
    if (argc == 1) {
        if (lib) return 1;
        const char *error = dlerror();
        return !error || !strstr(error, "liboriginal.so");
    }
    if (!lib) return 2;
    int (*verify)(void) = dlsym(lib, "verify");
    return !verify || verify() || dlclose(lib);
}
"#,
    );
    let exe = link(&t, "search", &[&main], &["-ldl"]);
    Command::new(&exe).env_remove("LD_AUDIT").checked_as("confirm the original dependency is absent");
    Command::new(exe).env("LD_AUDIT", audit).arg("audited").checked_as("resolve a version through audit replacement");
}

#[test]
fn nodelete_data_relocation_preserves_its_dlopen_provider() {
    // The global-scope data-relocation case from elf/tst-dlopen-nodelete-reloc.
    let mut t = TestDir::new();
    let provider = t.obj("state.c", "int shared_state = 17;", &["-fPIC"]);
    link(&t, "libstate.so", &[&provider], &["-shared"]);
    let consumer = t.obj("keep.c", "extern int shared_state; int *state_pointer = &shared_state;", &["-fPIC"]);
    let keeper = link(&t, "libkeep.so", &[&consumer], &["-shared", "-Wl,-z,nodelete"]);
    let tags = readelf_stdout(&["-Wd"], &keeper);
    assert!(tags.lines().any(|line| line.contains("FLAGS_1") && line.contains("NODELETE")), "{tags}");
    assert!(!tags.contains("libstate.so"), "{tags}");
    let relocs = readelf_stdout(&["-Wr"], &keeper);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_64") && line.contains(" shared_state ")), "{relocs}");
    let main = t.object(
        "main.c",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int main(void) {
    void *provider = dlopen("./libstate.so", RTLD_GLOBAL | RTLD_NOW);
    if (!provider) return 1;
    int *state = dlsym(provider, "shared_state");
    if (!state || *state != 17) return 2;
    void *keeper = dlopen("./libkeep.so", RTLD_LOCAL | RTLD_NOW);
    if (!keeper) return 3;
    int **retained = dlsym(keeper, "state_pointer");
    if (!retained || *retained != state) return 4;
    *state = 42;
    if (dlclose(keeper) || dlclose(provider)) return 5;
    provider = dlopen("./libstate.so", RTLD_NOLOAD | RTLD_NOW);
    if (!provider) return 6;
    int *after = dlsym(provider, "shared_state");
    return !after || after != state || *after != 42 || dlclose(provider);
}
"#,
    );
    let exe = link(&t, "nodelete", &[&main], &["-ldl"]);
    command_in(exe, t.dir.path()).checked_as("check NODELETE propagation through a data relocation");
}

#[test]
fn large_tls_alignments_keep_initialized_and_zero_fill_values() {
    // elf/tst-tlsalign and tst-tlsalign-extern test each alignment in both
    // TLS storage classes, through definitions in another translation unit.
    let mut t = TestDir::new();
    let values = t.obj(
        "values.c",
        r#"
__thread int small = 11;
__thread int medium __attribute__((aligned(32))) = 23;
__thread int large __attribute__((aligned(4096))) = 37;
__thread int zero_small;
__thread int zero_medium __attribute__((aligned(32)));
__thread int zero_large __attribute__((aligned(4096)));
"#,
        &["-fPIC"],
    );
    let main = t.obj(
        "main.c",
        r#"
#include <stdint.h>
extern __thread int small, medium, large, zero_small, zero_medium, zero_large;
int main(void) {
    int *addresses[] = {&small, &medium, &large, &zero_small, &zero_medium, &zero_large};
    int alignments[] = {4, 32, 4096, 4, 32, 4096};
    int expected[] = {11, 23, 37, 0, 0, 0};
    for (int i = 0; i < 6; ++i)
        if ((uintptr_t)addresses[i] % alignments[i] || *addresses[i] != expected[i]) return i + 1;
    return 0;
}
"#,
        &["-fPIE"],
    );
    let library = link(&t, "libalign.so", &[&values], &["-shared", "-Wl,-soname,libalign.so"]);
    let shared = link(&t, "align-shared", &[&main, &library], &["-Wl,-rpath,$ORIGIN"]);
    let local = link(&t, "align-local", &[&main, &values], &["-pie"]);
    for image in [&library, &local] {
        let headers = readelf_stdout(&["-Wl"], image);
        assert!(
            headers.lines().any(|line| line.trim_start().starts_with("TLS ") && line.ends_with("0x1000")),
            "{headers}"
        );
    }
    for image in [shared, local] {
        Command::new(image).checked_as("check aligned initial TLS contents");
    }
}

#[test]
fn dlinfo_tracks_lazy_tls_allocation_and_the_linked_template() {
    // elf/tst-tls-dlinfo checks the module ID and lazy allocation of TLS.
    let mut t = TestDir::new();
    let values = t.obj(
        "alloc.c",
        r#"
__thread int first = 17;
int *access_tls(void) { return &first; }
"#,
        &["-fPIC", "-mtls-dialect=gnu"],
    );
    let library = link(&t, "liballoc.so", &[&values], &["-shared"]);
    let relocations = readelf_stdout(&["-Wr"], &library);
    assert!(relocations.lines().any(|line| line.contains("DTPMOD64") && line.contains(" first ")), "{relocations}");
    let main = t.object(
        "main.c",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stddef.h>
int main(void) {
    void *lib = dlopen("./liballoc.so", RTLD_LAZY);
    if (!lib) return 1;
    size_t id = 0;
    void *block;
    if (dlinfo(lib, RTLD_DI_TLS_MODID, &id) || !id) return 2;
    if (dlinfo(lib, RTLD_DI_TLS_DATA, &block) || block) return 3;
    int *(*access_tls)(void) = dlsym(lib, "access_tls");
    if (!access_tls) return 4;
    int *value = access_tls();
    if (!value || *value != 17) return 5;
    if (dlinfo(lib, RTLD_DI_TLS_DATA, &block) || block != value) return 6;
    return dlsym(lib, "first") != value || dlclose(lib);
}
"#,
    );
    let exe = link(&t, "tls-info", &[&main], &["-ldl"]);
    command_in(exe, t.dir.path()).checked_as("inspect allocation of the linked TLS module");
}

#[test]
fn ifunc_calls_and_pointers_agree_across_visibility_modes() {
    // elf/ifuncmain1 calls the same functions through direct, imported
    // and returned pointers, including hidden and protected IFUNCs. With
    // PIC callers, GNU ld can use a DSO-local PLT for a protected IFUNC.
    let mut t = TestDir::new();
    let resolvers = t.obj(
        "resolve.c",
        r#"
typedef int Func(void);
static int public_body(void) { return 41; }
static int protected_body(void) { return 42; }
static int hidden_body(void) { return 43; }
static Func *resolve_public(void) { return public_body; }
static Func *resolve_protected(void) { return protected_body; }
static Func *resolve_hidden(void) { return hidden_body; }
__attribute__((ifunc("resolve_public"))) int from_public(void);
__attribute__((ifunc("resolve_protected"), visibility("protected"))) int from_protected(void);
__attribute__((ifunc("resolve_hidden"), visibility("hidden"))) int from_hidden(void);
Func *public_pointer(void) { return from_public; }
Func *protected_pointer(void) { return from_protected; }
Func *hidden_pointer(void) { return from_hidden; }
int hidden_call(void) { return from_hidden(); }
"#,
        &["-fPIC"],
    );
    let library = link(&t, "libresolvers.so", &[&resolvers], &["-shared", "-Wl,-soname,libresolvers.so"]);
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
    // `protected_pointer` takes the protected IFUNC's address PC-relatively,
    // which makes its `.iplt` stub the one address every module sees: it is
    // exported as a FUNC there (GNU ld exports the IFUNC, and the library's
    // own pointer then differs from the program's).
    assert!(
        symbols.lines().any(|line| line.split_whitespace().nth(3) == Some("FUNC")
            && line.contains("PROTECTED")
            && line.ends_with(" from_protected")),
        "{symbols}"
    );
    assert!(!symbols.split_whitespace().any(|field| field == "from_hidden"), "{symbols}");
    let main = t.obj(
        "main.c",
        r#"
typedef int Func(void);
int from_public(void), from_protected(void), hidden_call(void);
Func *public_pointer(void), *protected_pointer(void), *hidden_pointer(void);
Func *volatile saved_public = from_public;
Func *volatile saved_protected = from_protected;
int main(void) {
    if (from_public() != 41 || from_protected() != 42 || hidden_call() != 43) return 1;
    if (saved_public != public_pointer() || saved_protected != protected_pointer()) return 2;
    return saved_public() != 41 || saved_protected() != 42
        || protected_pointer()() != 42 || hidden_pointer()() != 43;
}
"#,
        &["-fPIC"],
    );
    for binding in ["-Wl,-z,lazy", "-Wl,-z,now"] {
        let exe = link(&t, "ifunc", &[&main, &library], &["-pie", "-Wl,-rpath,$ORIGIN", binding]);
        Command::new(exe).checked_as("check pointer identity of linked IFUNCs");
    }
}
