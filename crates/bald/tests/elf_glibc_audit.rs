//! GNU loader auditing cases adapted from glibc's elf suite.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn link(t: &TestDir, file: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(file);
    output_ok(
        with_bald("cc", t)
            .current_dir(t.dir.path())
            .arg("-Wl,--no-as-needed")
            .args(inputs)
            .args(flags)
            .arg("-Wl,-rpath,$ORIGIN")
            .arg("-o")
            .arg(&image),
        &format!("link audit fixture {file}"),
    );
    image
}

fn module(t: &mut TestDir, file: &str, source: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    module_cc(t, file, source, inputs, flags, &[])
}

fn module_cc(
    t: &mut TestDir,
    file: &str,
    source: &str,
    inputs: &[&Path],
    flags: &[&str],
    compile_flags: &[&str],
) -> PathBuf {
    let source = source.replace(
        "#define _GNU_SOURCE
",
        "",
    );
    let options: Vec<_> =
        ["-D_GNU_SOURCE", "-fPIC", "-fno-stack-protector"].into_iter().chain(compile_flags.iter().copied()).collect();
    let object = t.obj(&format!("{file}.c"), &source, &options);
    let mut objects = vec![object.as_path()];
    objects.extend_from_slice(inputs);
    let soname = format!("-Wl,-soname,{file}");
    let args = ["-shared", soname.as_str()].into_iter().chain(flags.iter().copied()).collect::<Vec<_>>();
    link(t, file, &objects, &args)
}

fn program(t: &mut TestDir, source: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let object = t.obj("program.c", source, &["-fPIE", "-fno-builtin"]);
    let mut objects = vec![object.as_path()];
    objects.extend_from_slice(inputs);
    let args = ["-pie", "-ldl"].into_iter().chain(flags.iter().copied()).collect::<Vec<_>>();
    link(t, "program", &objects, &args)
}

fn run(t: &TestDir, exe: &Path, auditor: Option<&Path>, bind_now: bool) -> Output {
    let mut command = Command::new(exe);
    command.env_remove("LD_BIND_NOW").env_remove("LD_AUDIT").env("LD_LIBRARY_PATH", t.dir.path());
    if let Some(auditor) = auditor {
        command.env("LD_AUDIT", auditor);
    }
    if bind_now {
        command.env("LD_BIND_NOW", "1");
    }
    output_ok(&mut command, "run under the glibc audit interface")
}

const PWD: &str = r#"
#include <stdio.h>
#include <unistd.h>
#include <stdlib.h>
int main(void) {
    char *dir = getcwd(0, 0);
    if (!dir) return 1;
    puts(dir);
    free(dir);
    return 0;
}
"#;

const LOG_NAMES: &str = r#"
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>
unsigned int la_version(unsigned int version) {
    dprintf(2, "version\n");
    return LAV_CURRENT;
}
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {
    const char *path = map->l_name;
    const char *slash = strrchr(path, '/');
    dprintf(2, "open %s\n", slash ? slash + 1 : path);
    return 0;
}
void la_activity(uintptr_t *cookie, unsigned int state) {
    dprintf(2, "activity %u\n", state);
}
void la_preinit(uintptr_t *cookie) { dprintf(2, "preinit\n"); }
"#;

fn audited_pwd(math_dependency: bool) {
    let mut t = TestDir::new();
    let audit = module(&mut t, "audit.so", LOG_NAMES, &[], &[]);
    let flags = if math_dependency { &["-lm"][..] } else { &[][..] };
    let exe = program(&mut t, PWD, &[], flags);
    let out = Command::new(exe).current_dir(t.dir.path()).env("LD_AUDIT", audit).checked_as("run audited pwd fixture");
    assert_eq!(out.stdout, format!("{}\n", t.dir.path().display()).as_bytes());
    let log = String::from_utf8(out.stderr).unwrap();
    assert_eq!(log.lines().next(), Some("version"));
    assert!(log.lines().any(|line| line == "open libc.so.6"), "{log}");
    assert_eq!(log.lines().any(|line| line == "open libm.so.6"), math_dependency, "{log}");
    assert!(log.contains("activity 1\n") && log.contains("activity 0\n") && log.contains("preinit\n"), "{log}");
}

#[test]
fn tst_audit1() {
    audited_pwd(false);
}

#[test]
fn tst_audit8() {
    audited_pwd(true);
}

#[test]
fn tst_audit9() {
    let mut t = TestDir::new();
    let audit = module(
        &mut t,
        "audit.so",
        r#"
#include <link.h>
#include <stdio.h>
static __thread int activity_count;
unsigned int la_version(unsigned int v) {return v;}
void la_activity(uintptr_t *cookie, unsigned int state) {
    dprintf(2, "activity %d\n", ++activity_count);
}
"#,
        &[],
        &[],
    );
    module(&mut t, "tls.so", "__thread int tls; int next_tls(void) {return ++tls;}", &[], &[]);
    let exe = program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *h = dlopen("$ORIGIN/tls.so", RTLD_LAZY);
    if (!h) return 1;
    int (*next)(void) = dlsym(h, "next_tls");
    if (!next) return 2;
    printf("%d\n", next());
    return dlclose(h);
}
"#,
        &[],
        &[],
    );
    let out = run(&t, &exe, Some(&audit), false);
    assert_eq!(out.stdout, b"1\n");
    let log = String::from_utf8(out.stderr).unwrap();
    let seq = log.lines().map(|line| line.strip_prefix("activity ").unwrap().parse().unwrap()).collect::<Vec<usize>>();
    assert!(seq.len() >= 4, "{log}");
    let start = usize::from(seq.get(1) == Some(&1));
    // glibc may establish the final main-thread TLS block after its initial
    // LA_ACT_ADD callback. Subsequent activity shares the same TLS instance.
    assert_eq!(seq[start..], (1..=seq.len() - start).collect::<Vec<_>>());
}

#[test]
fn tst_audit12() {
    let mut t = TestDir::new();
    std::fs::write(t.path("versions"), "TEST_1 { global: value; local: *; };").unwrap();
    let origin = module(&mut t, "original.so", "int value(void) {return 42;}", &[], &["-Wl,--version-script=versions"]);
    let replacement =
        module(&mut t, "replacement.so", "int value(void) {return 43;}", &[], &["-Wl,--version-script=versions"]);
    module(&mut t, "consumer.so", "int value(void); int call(void) {return value();}", &[&origin], &[]);
    let audit = module(
        &mut t,
        "audit.so",
        &format!(
            r#"
#include <link.h>
#include <string.h>
unsigned int la_version(unsigned int v) {{return LAV_CURRENT;}}
char *la_objsearch(const char *name, uintptr_t *cookie, unsigned int flag) {{
    return strcmp(name, "original.so") == 0 ? "{}" : (char *)name;
}}
"#,
            replacement.display()
        ),
        &[],
        &[],
    );
    let exe = program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *h = dlopen("$ORIGIN/consumer.so", RTLD_LAZY);
    if (!h) {fputs(dlerror(), stderr);return 1;}
    int (*call)(void) = dlsym(h, "call");
    if (!call) return 2;
    printf("%d\n", call());
    return dlclose(h);
}
"#,
        &[],
        &[],
    );
    assert_eq!(run(&t, &exe, None, false).stdout, b"42\n");
    assert_eq!(run(&t, &exe, Some(&audit), false).stdout, b"43\n");
}

#[test]
fn tst_audit13() {
    let mut t = TestDir::new();
    let audit = module(
        &mut t,
        "invalid.so",
        r#"
#include <link.h>
#include <stdlib.h>
unsigned int la_version(unsigned int version) { return version + 1; }
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) { abort(); }
void la_activity(uintptr_t *cookie, unsigned int state) { abort(); }
void la_preinit(uintptr_t *cookie) { abort(); }
"#,
        &[],
        &[],
    );
    let exe = program(&mut t, "#include <stdio.h>\nint main(void) { puts(\"plt call\"); }", &[], &[]);
    let out = run(&t, &exe, Some(&audit), false);
    assert_eq!(out.stdout, b"plt call\n");
    let error = String::from_utf8(out.stderr).unwrap();
    assert!(error.contains("audit interface '") && error.contains("version"), "{error}");
}

fn audit_tags(auditors: &[&str], depaudit: Option<&str>, new_dtags: bool) {
    let mut t = TestDir::new();
    let mut names = auditors.to_vec();
    names.extend(depaudit);
    for name in &names {
        let source = format!(
            "#include <link.h>\n#include <unistd.h>\n\
             unsigned int la_version(unsigned int v) {{\n\
                 static const char marker[] = \"info: {name} loaded\\n\";\n\
                 write(1, marker, sizeof(marker)-1); return LAV_CURRENT; }}"
        );
        module(&mut t, name, &source, &[], &[]);
    }
    let tags = if new_dtags { "--enable-new-dtags" } else { "--disable-new-dtags" };
    let audit_flag = format!("-Wl,{tags},--audit={}", auditors.join(":"));
    let mut flags = vec![audit_flag];
    if let Some(name) = depaudit {
        flags.push(format!("-Wl,--depaudit={name}"));
    }
    let args = flags.iter().map(String::as_str).collect::<Vec<_>>();
    let exe = program(&mut t, "int main(void) {return 0;}", &[], &args);
    let dynamic = readelf_stdout(&["-Wd"], &exe);
    assert!(dynamic.lines().any(|line| line.contains("(AUDIT)") && line.contains(&auditors.join(":"))), "{dynamic}");
    assert_eq!(dynamic.contains("(DEPAUDIT)"), depaudit.is_some(), "{dynamic}");
    let expected = names.iter().map(|name| format!("info: {name} loaded\n")).collect::<String>();
    assert_eq!(run(&t, &exe, None, false).stdout, expected.as_bytes());
}

#[test]
fn tst_audit14() {
    audit_tags(&["tst-auditlogmod-1.so"], None, false);
}

#[test]
fn tst_audit14a() {
    audit_tags(&["tst-auditlogmod-1.so"], None, true);
}

#[test]
fn tst_audit15() {
    audit_tags(&["tst-auditlogmod-1.so"], Some("tst-auditlogmod-2.so"), true);
}

#[test]
fn tst_audit16() {
    audit_tags(&["tst-auditlogmod-1.so", "tst-auditlogmod-2.so"], Some("tst-auditlogmod-3.so"), true);
}

#[test]
fn tst_audit17() {
    let mut t = TestDir::new();
    let source = r#"
#include <link.h>
unsigned int la_version(unsigned int v) {
    static const char msg[] = "freestanding audit loaded\n";
    long ret;
    asm volatile ("syscall" : "=a"(ret) : "a"(1L), "D"(2L), "S"(msg), "d"(sizeof(msg)-1)
                  : "rcx", "r11", "memory");
    return ret == sizeof(msg)-1 ? LAV_CURRENT : 0;
}
"#;
    let audit = module(&mut t, "freestanding.so", source, &[], &["-nostdlib"]);
    let tags = readelf_stdout(&["-Wd"], &audit);
    assert!(!tags.contains("(NEEDED)"), "{tags}");
    let exe = program(&mut t, "int main(void) {return 0;}", &[], &[]);
    assert_eq!(run(&t, &exe, Some(&audit), false).stderr, b"freestanding audit loaded\n");
}

const TRACE_BINDINGS: &str = r#"
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>
unsigned int la_version(unsigned int v) {return LAV_CURRENT;}
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {
    return LA_FLG_BINDTO | LA_FLG_BINDFROM;
}
uintptr_t la_symbind64(Elf64_Sym *sym, unsigned idx, uintptr_t *ref, uintptr_t *def,
                       unsigned *flags, const char *name) {
    if (strncmp(name, "check_", 6) == 0) dprintf(2, "bind %s\n", name);
    return sym->st_value;
}
"#;

fn audited_bindings(mode: char) {
    let mut t = TestDir::new();
    let audit = module(&mut t, "trace.so", TRACE_BINDINGS, &[], &[]);
    let bare_flags = ["-nostdlib", "-Wl,-z,now"];
    let with_now = ["-Wl,-z,now"];
    let with_lazy = ["-Wl,-z,lazy"];
    let left_flags: &[&str] = match mode {
        'b' => &bare_flags,
        'd' => &with_now,
        _ => &with_lazy,
    };
    let right_flags = if mode == 'b' { &bare_flags[..] } else { &with_lazy[..] };
    let leaf =
        if mode == 'd' { Some(module(&mut t, "leaf.so", "int check_leaf(void) {return 30;}", &[], &[])) } else { None };
    let left_source = if mode == 'd' {
        "int check_leaf(void); int check_one(void) {return 1;} int check_two(void) {return check_leaf()+2;}"
    } else {
        "int check_one(void) {return 1;} int check_two(void) {return 2;}"
    };
    let left_inputs = leaf.as_deref().into_iter().collect::<Vec<_>>();
    let left = module(&mut t, "left.so", left_source, &left_inputs, left_flags);
    let right = module(&mut t, "right.so", "int check_right(void) {return 10;}", &[], right_flags);
    if mode == 'b' {
        for dso in [&left, &right] {
            let tags = readelf_stdout(&["-Wd"], dso);
            assert!(!tags.contains("(VERSYM)") && !tags.contains("(NEEDED)"), "{tags}");
        }
    }
    let middle = if mode == 'd' { 32 } else { 2 };
    let source = if mode == 'b' {
        "#include <stdio.h>\nint check_one(void), check_two(void);\n\
         int main(void) {printf(\"%d %d\\n\", check_one(), check_two());}"
    } else {
        "#include <stdio.h>\nint check_one(void), check_two(void), check_right(void);\n\
         int main(void) {printf(\"%d %d %d\\n\", check_one(), check_two(), check_right());}"
    };
    let flags = if matches!(mode, 'a' | 'b') { &with_now } else { &with_lazy };
    let exe = program(&mut t, source, &[&left, &right], flags);
    let output = run(&t, &exe, Some(&audit), mode == 'c');
    let expected = if mode == 'b' { format!("1 {middle}\n") } else { format!("1 {middle} 10\n") };
    assert_eq!(output.stdout, expected.as_bytes());
    let log = String::from_utf8(output.stderr).unwrap();
    for symbol in ["check_one", "check_two"] {
        assert_eq!(log.lines().filter(|&line| line == format!("bind {symbol}")).count(), 1, "{log}");
    }
    assert_eq!(log.contains("bind check_right\n"), mode != 'b', "{log}");
    assert_eq!(log.contains("bind check_leaf\n"), mode == 'd', "{log}");
}

#[test]
fn tst_audit24a() {
    audited_bindings('a');
}

#[test]
fn tst_audit24b() {
    audited_bindings('b');
}

#[test]
fn tst_audit24c() {
    audited_bindings('c');
}

#[test]
fn tst_audit24d() {
    audited_bindings('d');
}

#[test]
fn tst_audit18() {
    let mut t = TestDir::new();
    let audit = format!(
        r#"
{LOG_NAMES}
char *la_objsearch(const char *name, uintptr_t *cookie, unsigned int flag) {{
    dprintf(2, "search %s\n", name);
    return (char *)name;
}}
unsigned int la_objclose(uintptr_t *cookie) {{ dprintf(2, "close\n"); return 0; }}
"#
    );
    let auditor = module(&mut t, "embedded.so", &audit, &[], &[]);
    module(&mut t, "target.so", "int foo(void) {return 10;}", &[], &["-Wl,--audit=embedded.so"]);
    let exe = program(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <unistd.h>
int main(void) {
    void *libc = dlmopen(LM_ID_NEWLM, "libc.so.6", RTLD_NOW);
    if (!libc) return 1;
    pid_t (*pid)(void) = dlsym(libc, "getpid");
    if (!pid || pid() != getpid() || dlclose(libc)) return 2;
    void *target = dlmopen(LM_ID_NEWLM, "target.so", RTLD_NOW);
    if (!target) return 3;
    int (*foo)(void) = dlsym(target, "foo");
    if (!foo) return 4;
    printf("%d\n", foo());
    return dlclose(target);
}
"#,
        &[],
        &[],
    );
    let out = run(&t, &exe, Some(&auditor), false);
    assert_eq!(out.stdout, b"10\n");
    let log = String::from_utf8(out.stderr).unwrap();
    for event in ["version\n", "open target.so\n", "search target.so\n", "activity 1\n", "close\n", "preinit\n"] {
        assert!(log.contains(event), "{log}");
    }
}

#[test]
fn tst_audit20() {
    let mut t = TestDir::new();
    let audit = module(
        &mut t,
        "audit.so",
        r#"
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
unsigned int la_version(unsigned int v) { return LAV_CURRENT; }
static void check(void) {
    if (dlopen("missing-audit-fixture.so", RTLD_NOW) || !dlerror()) abort();
    if (dlmopen(LM_ID_BASE, "missing-audit-fixture.so", RTLD_NOW) || !dlerror()) abort();
}
void la_activity(uintptr_t *cookie, unsigned int state) {
    if (state == LA_ACT_CONSISTENT) check();
}
void la_preinit(uintptr_t *cookie) { check(); dprintf(2, "missing objects refused\n"); }
"#,
        &[],
        &[],
    );
    let exe = program(&mut t, "int main(void) {return 0;}", &[], &[]);
    let out = run(&t, &exe, Some(&audit), false);
    assert_eq!(out.stderr, b"missing objects refused\n");
}

#[test]
fn tst_audit21() {
    let mut t = TestDir::new();
    let dep = module(&mut t, "tls.so", "__thread int zero; __thread int initialized = 0x20;", &[], &[]);
    let audit = module(
        &mut t,
        "audit.so",
        r#"
#include <ctype.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
static __thread int a __attribute__((tls_model("initial-exec")));
static __thread int b __attribute__((tls_model("initial-exec"))) = 0x10;
extern __thread int zero, initialized;
static volatile int result;
unsigned int la_version(unsigned int version) {
    if (a || b != 0x10 || zero || initialized != 0x20) abort();
    a = 1; b = 0x20; zero = 2; initialized = 0x40;
    result = isspace(' ');
    return LAV_CURRENT;
}
void la_activity(uintptr_t *cookie, unsigned int flag) {
    if (a != 1 || b != 0x20) {
        dprintf(2, "unexpected initial-exec TLS during audit activity: %d %d\n", a, b);
        abort();
    }
    result = isspace(' ');
}
void la_preinit(uintptr_t *cookie) {
    if (!result) abort();
    dprintf(2, "audit initial-exec TLS initialized\n");
}
"#,
        &[&dep],
        &[],
    );
    let exe = program(
        &mut t,
        r#"
#include <ctype.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
static volatile __thread int tls __attribute__((tls_model("initial-exec")));
static void *worker(void *arg) {
    if (tls) abort();
    tls = isspace(' ');
    return 0;
}
int main(void) {
    pthread_t thread;
    worker(0);
    if (pthread_create(&thread, 0, worker, 0) || pthread_join(thread, 0)) return 1;
    printf("%d\n", tls != 0);
}
"#,
        &[],
        &["-pthread"],
    );
    let out = run(&t, &exe, Some(&audit), false);
    assert_eq!(out.stdout, b"1\n");
    assert_eq!(out.stderr, b"audit initial-exec TLS initialized\n");
}

#[test]
fn tst_audit22() {
    let mut t = TestDir::new();
    module(
        &mut t,
        "vdso-audit.so",
        r#"
#include <link.h>
#include <stdio.h>
#include <string.h>
unsigned int la_version(unsigned int version) {return LAV_CURRENT;}
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {
    if (strstr(map->l_name, "linux-vdso"))
        dprintf(2, "%p\n", (void *)map->l_addr);
    return 0;
}
"#,
        &[],
        &[],
    );
    let exe = program(
        &mut t,
        r#"
#include <stdio.h>
#include <sys/auxv.h>
int main(void) { printf("%p\n", (void *)getauxval(AT_SYSINFO_EHDR)); }
"#,
        &[],
        &["-Wl,--audit=vdso-audit.so"],
    );
    let out = run(&t, &exe, None, false);
    assert_ne!(out.stdout, b"(nil)\n");
    assert_eq!(out.stdout, out.stderr);
}

#[test]
fn tst_audit23() {
    // glibc 2.41 behaviour: a GNU ld 2.44 link fails it alike on glibc 2.39.
    bald_test_support_host_tools::skip_unless!(bald_test_support_dynamic::loader_probe::glibc_at_least(2, 41));
    let mut t = TestDir::new();
    let audit = module(
        &mut t,
        "lifetime-audit.so",
        r#"
#include <link.h>
#include <stdio.h>
#include <string.h>
unsigned int la_version(unsigned int v) {return LAV_CURRENT;}
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {
    *cookie = (uintptr_t)map;
    const char *name = map->l_name;
    const char *slash = strrchr(name, '/');
    dprintf(2, "open %p %ld %s\n", map, id, *name ? (slash ? slash+1 : name) : "main");
    return 0;
}
unsigned int la_objclose(uintptr_t *cookie) { dprintf(2, "close %p\n", (void *)*cookie); return 0; }
void la_activity(uintptr_t *cookie, unsigned int flag) {dprintf(2, "activity %u\n", flag);}
"#,
        &[],
        &[],
    );
    module(&mut t, "opened.so", "int data;", &[], &[]);
    let exe = program(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
int main(void) {
    void *ordinary = dlopen("opened.so", RTLD_NOW);
    if (!ordinary) return 1;
    void *separate = dlmopen(LM_ID_NEWLM, "libc.so.6", RTLD_NOW);
    if (!separate) return 2;
    return dlclose(separate);
}
"#,
        &[],
        &[],
    );
    for bind_now in [false, true] {
        let out = run(&t, &exe, Some(&audit), bind_now);
        let log = String::from_utf8(out.stderr).unwrap();
        let mut objects = std::collections::BTreeMap::new();
        let mut closed = std::collections::BTreeSet::new();
        let mut last_activity = None;
        for line in log.lines() {
            let parts = line.split_whitespace().collect::<Vec<_>>();
            match parts[..] {
                ["open", map, id, name] => assert!(objects.insert(map, (id, name)).is_none(), "{log}"),
                ["close", map] => {
                    assert_eq!(last_activity, Some("2"), "{log}");
                    assert!(objects.contains_key(map) && closed.insert(map), "{log}");
                }
                ["activity", state] => last_activity = Some(state),
                _ => panic!("unexpected audit trace: {line}"),
            }
        }
        assert_eq!(last_activity, Some("0"), "{log}");
        let other = objects.values().filter(|(id, _)| *id != "0").collect::<Vec<_>>();
        assert_eq!(other.len(), 2, "{log}");
        assert_eq!(other[0].0, other[1].0, "{log}");
        assert!(other.iter().any(|entry| entry.1 == "libc.so.6"), "{log}");
        assert!(other.iter().any(|entry| entry.1.starts_with("ld-linux")), "{log}");
        assert!(objects.values().any(|entry| *entry == ("0", "opened.so")), "{log}");
        for (map, (_, name)) in objects {
            assert_eq!(closed.contains(map), !name.starts_with("linux-vdso"), "{log}");
        }
    }
}

#[test]
fn tst_auditmany() {
    let mut t = TestDir::new();
    let paths = (1..=9)
        .map(|id| {
            module(
                &mut t,
                &format!("audit-{id}.so"),
                &format!(
                    r#"
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
unsigned int la_version(unsigned version) {{dprintf(2, "version {id}\n"); return LAV_CURRENT;}}
unsigned int la_objopen(struct link_map *map, Lmid_t ns, uintptr_t *cookie) {{
    *cookie = ((uintptr_t)map) ^ {id};
    dprintf(2, "open {id} %p %lx\n", map, *cookie);
    return 0;
}}
unsigned int la_objclose(uintptr_t *cookie) {{
    dprintf(2, "close {id} %lx\n", *cookie);
    return 0;
}}
"#
                ),
                &[],
                &[],
            )
        })
        .collect::<Vec<_>>();
    let exe = program(&mut t, "int main(void) {return 0;}", &[], &[]);
    let auditors = std::env::join_paths(&paths).unwrap();
    let out = Command::new(exe)
        .env("LD_AUDIT", auditors)
        .env("GLIBC_TUNABLES", "glibc.rtld.nns=4")
        .checked_as("run with nine auditing namespaces");
    let log = String::from_utf8(out.stderr).unwrap();
    for id in 1..=9 {
        assert_eq!(log.lines().filter(|line| *line == format!("version {id}")).count(), 1, "{log}");
        let mut counts = (0, 0);
        for line in log.lines() {
            let fields = line.split_whitespace().collect::<Vec<_>>();
            match fields[..] {
                ["open", owner, map, cookie] if owner.parse::<usize>().unwrap() == id => {
                    let addr = usize::from_str_radix(map.trim_start_matches("0x"), 16).unwrap();
                    assert_eq!(usize::from_str_radix(cookie, 16).unwrap(), addr ^ id, "{line}");
                    counts.0 += 1;
                }
                ["close", owner, _cookie] if owner.parse::<usize>().unwrap() == id => counts.1 += 1,
                _ => {}
            }
        }
        assert!(counts.0 >= 3 && counts.1 >= 3, "{log}");
    }
}

const BINDING_AUDITOR: &str = r#"
#include <link.h>
#include <stdio.h>
#include <string.h>
unsigned int la_version(unsigned int v) {return v;}
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {
    return LA_FLG_BINDFROM | LA_FLG_BINDTO;
}
uintptr_t la_symbind64(Elf64_Sym *symbol, unsigned int index, uintptr_t *from, uintptr_t *to,
                       unsigned int *flags, const char *name) {
    if (!strncmp(name, "audit_target", 12)) {
        unsigned int no_plt = LA_SYMB_NOPLTENTER | LA_SYMB_NOPLTEXIT;
        dprintf(2, "%s %u\n", name, ((*flags & no_plt) == no_plt));
    }
    return symbol->st_value;
}
"#;

#[test]
fn tst_audit19a() {
    let mut t = TestDir::new();
    let audit =
        module(&mut t, "audit.so", "#include <link.h>\nunsigned int la_version(unsigned int v) {return v;}", &[], &[]);
    module(&mut t, "loaded.so", "int value(void) {return 42;}", &[], &[]);
    let main = program(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    void *h = dlopen("loaded.so", RTLD_NOW);
    struct link_map *map = NULL;
    if (!h || dlinfo(h, RTLD_DI_LINKMAP, &map) != 0 || !map || !strstr(map->l_name, "loaded.so")) return 1;
    int (*value)(void) = dlsym(h, "value");
    if (!value || value() != 42) return 2;
    puts("loaded");
    return dlclose(h);
}
"#,
        &[],
        &[],
    );
    let out = run(&t, &main, Some(&audit), false);
    assert_eq!(out.stdout, b"loaded\n");
    assert!(out.stderr.is_empty());
}

#[test]
fn tst_audit19b() {
    let mut t = TestDir::new();
    let audit = module(&mut t, "audit.so", BINDING_AUDITOR, &[], &[]);
    let library = module(&mut t, "target.so", "int audit_target(void) {return 10;}", &[], &[]);
    let exe = program(
        &mut t,
        "int audit_target(void); int main(void) {return audit_target() != 10;}",
        &[&library],
        &["-Wl,-z,now"],
    );
    let out = run(&t, &exe, Some(&audit), true);
    assert_eq!(out.stderr, b"audit_target 1\n");
}

fn audit_binding_flags(now: bool) {
    let mut t = TestDir::new();
    let audit = module(&mut t, "audit.so", BINDING_AUDITOR, &[], &[]);
    let leaf_now = module(&mut t, "leaf-now.so", "int audit_target_leaf_now(void) {return 17;}", &[], &[]);
    let leaf_lazy = module(&mut t, "leaf-lazy.so", "int audit_target_leaf_lazy(void) {return 25;}", &[], &[]);
    let first = module(
        &mut t,
        "now.so",
        "int audit_target_leaf_now(void); int audit_target_now(void) {return audit_target_leaf_now();}",
        &[&leaf_now],
        &["-Wl,-z,now"],
    );
    let second = module(
        &mut t,
        "lazy.so",
        "int audit_target_leaf_lazy(void); int audit_target_lazy(void) {return audit_target_leaf_lazy();}",
        &[&leaf_lazy],
        &["-Wl,-z,lazy"],
    );
    let exe = program(
        &mut t,
        r#"
int audit_target_now(void), audit_target_lazy(void);
int main(void) {
    int first = audit_target_now(), second = audit_target_lazy();
    return first != 17 || second != 25;
}
"#,
        &[&first, &second],
        &[if now { "-Wl,-z,now" } else { "-Wl,-z,lazy" }],
    );
    for forced in [false, true] {
        let out = run(&t, &exe, Some(&audit), forced);
        let log = String::from_utf8(out.stderr).unwrap();
        let observed: std::collections::BTreeMap<_, _> = log
            .lines()
            .map(|line| line.split_once(' ').unwrap_or_else(|| panic!("unexpected audit output: {line}")))
            .collect();
        assert_eq!(
            observed,
            [
                ("audit_target_now", if now || forced { "1" } else { "0" }),
                ("audit_target_lazy", if now || forced { "1" } else { "0" }),
                ("audit_target_leaf_now", "1"),
                ("audit_target_leaf_lazy", if forced { "1" } else { "0" }),
            ]
            .into_iter()
            .collect(),
            "{log}"
        );
    }
}

#[test]
fn tst_audit25a() {
    audit_binding_flags(false);
}

#[test]
fn tst_audit25b() {
    audit_binding_flags(true);
}

#[test]
fn tst_audit28() {
    let mut t = TestDir::new();
    let audit = module(
        &mut t,
        "audit.so",
        r#"
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
static void check(int test) {if (!test) _exit(1);}
unsigned int la_version(unsigned int version) {
    void *math = dlopen("libm.so.6", RTLD_NOW | RTLD_LOCAL);
    check(math != NULL && dlsym(math, "sincos") != NULL);
    check(dlsym(math, "SINCOS") == NULL);
    const char *error = dlerror();
    check(error && strstr(error, "undefined symbol: SINCOS"));
    check(dlclose(math) == 0 && dlerror() == NULL);
    void *self = dlopen("libc.so.6", RTLD_NOW | RTLD_NOLOAD);
    check(self != NULL);
    void *symbol = dlsym(self, "_exit");
    check(symbol != NULL && symbol == dlvsym(self, "_exit", "GLIBC_2.2.5"));
    struct link_map *map = NULL;
    check(dlinfo(self, RTLD_DI_LINKMAP, &map) == 0 && (void *)map == self);
    Dl_info info;
    struct link_map *actual = NULL;
    check(dladdr1(symbol, &info, (void **)&actual, RTLD_DL_LINKMAP) != 0 && actual == map);
    check(info.dli_saddr == symbol && strstr(info.dli_fname, "libc.so.6"));
    struct dl_find_object containing;
    check(_dl_find_object(symbol, &containing) == 0 && containing.dlfo_link_map == map);
    void *separate = dlmopen(LM_ID_NEWLM, "libc.so.6", RTLD_NOW);
    check(separate != NULL && separate != self);
    check(dlsym(separate, "_exit") != symbol);
    check(dlclose(separate) == 0 && dlclose(self) == 0);
    dprintf(2, "audit namespace\n");
    return version;
}
char *la_objsearch(const char *name, uintptr_t *cookie, unsigned int flag) {
    return (char *)(strcmp(name, "mapped to libc") == 0 ? "libc.so.6" : name);
}
"#,
        &[],
        &[],
    );
    let exe = program(
        &mut t,
        r#"
#include <dlfcn.h>
int main(void) {
    void *mapped = dlopen("mapped to libc", RTLD_NOW);
    void *libc = dlopen("libc.so.6", RTLD_NOW | RTLD_NOLOAD);
    return !mapped || mapped != libc || dlclose(libc) || dlclose(mapped);
}
"#,
        &[],
        &[],
    );
    assert_eq!(run(&t, &exe, Some(&audit), false).stderr, b"audit namespace\n");
}

#[test]
fn tst_audit2() {
    let mut t = TestDir::new();
    module(&mut t, "alloc.so", "int value(void) {return 42;}", &[], &[]);
    let exe = program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
extern void *__libc_calloc(size_t, size_t);
static __thread unsigned int template[] = {0xabcdef72, 0xd8675309};
static __thread unsigned int calls;
void *calloc(size_t n, size_t size) {
    if (calls++ == 0) {
        if (template[0] != 0xabcdef72 || template[1] != 0xd8675309) abort();
        template[0] = 0xd8675309;
        template[1] = 0xabcdef72;
    }
    return __libc_calloc(n, size);
}
int main(void) {
    void *h = dlopen("$ORIGIN/alloc.so", RTLD_LAZY);
    if (!h || dlclose(h)) return 1;
    if (!calls || template[0] != 0xd8675309 || template[1] != 0xabcdef72) return 2;
    puts("TLS ready");
    return 0;
}
"#,
        &[],
        &["-rdynamic"],
    );
    assert_eq!(run(&t, &exe, None, false).stdout, b"TLS ready\n");
}

fn descriptor_audit(startup: bool) {
    let mut t = TestDir::new();
    let audit = module(&mut t, "audit.so", LOG_NAMES, &[], &[]);
    let leaf = module_cc(
        &mut t,
        "tls-dep.so",
        "__thread int global2; void set_second(int v) {global2 = v;}",
        &[],
        &[],
        &["-mtls-dialect=gnu2"],
    );
    let root = module_cc(
        &mut t,
        "tls-root.so",
        r#"
extern __thread int global2;
__thread int global1;
static __thread int local1, local2;
void set_second(int);
int tls_test(void) {
    if (global1 || global2 || local1 || local2) return 1;
    ++global1;
    ++global2;
    ++local1;
    ++local2;
    set_second(10);
    return global1 != 1 || global2 != 10 || local1 != 1 || local2 != 1;
}
"#,
        &[&leaf],
        &[],
        &["-mtls-dialect=gnu2"],
    );
    let relocations = readelf_stdout(&["-Wr"], &root);
    assert!(relocations.contains("R_X86_64_TLSDESC"), "{relocations}");
    let deps = if startup { &[root.as_path()][..] } else { &[][..] };
    let main = program(
        &mut t,
        &format!(
            "#define STARTUP {}\n{}",
            u8::from(startup),
            r#"
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#if STARTUP
int tls_test(void);
#endif
static int (*verify)(void);
static void *worker(void *ok) {return verify() ? NULL : ok;}
int main(void) {
    void *h = NULL;
#if STARTUP
    verify = tls_test;
#else
    h = dlopen("tls-root.so", RTLD_NOW);
    if (!h) return 1;
    verify = dlsym(h, "tls_test");
    if (!verify) return 2;
#endif
    pthread_t thread;
    int ok;
    void *result;
    if (pthread_create(&thread, NULL, worker, &ok) || pthread_join(thread, &result)) return 3;
    if (result != &ok || (h && dlclose(h))) return 4;
    puts("TLS checked");
    return 0;
}
"#
        ),
        deps,
        &["-pthread"],
    );
    let out = run(&t, &main, Some(&audit), false);
    assert_eq!(out.stdout, b"TLS checked\n");
    let log = String::from_utf8(out.stderr).unwrap();
    assert!(log.contains("open tls-root.so") && log.contains("open tls-dep.so"), "{log}");
}

#[test]
fn tst_audit_tlsdesc() {
    descriptor_audit(true);
}

#[test]
fn tst_audit_tlsdesc_dlopen2() {
    let mut t = TestDir::new();
    let list = r#"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
static void check_tls(void) {
    void *modules[19];
    for (int i = 0; i < 19; ++i) {
        char name[32];
        snprintf(name, sizeof name, "audit-tls-%d.so", i);
        modules[i] = dlopen(name, RTLD_NOW);
        if (!modules[i]) {fputs(dlerror(), stderr); abort();}
        int (*bump)(void) = dlsym(modules[i], "bump");
        if (!bump || bump() != 1 || bump() != 2) abort();
    }
    for (int i = 18; i >= 0; --i) if (dlclose(modules[i])) abort();
}
"#;
    let audit = module(
        &mut t,
        "namespace.so",
        &format!(
            "#include <link.h>\n{list}\nunsigned int la_version(unsigned int version) {{return version;}}\n\
             void la_preinit(uintptr_t *cookie) {{check_tls(); dprintf(2,\"auditor TLS checked\\n\");}}"
        ),
        &[],
        &[],
    );
    for index in 0..19 {
        let dso = module_cc(
            &mut t,
            &format!("audit-tls-{index}.so"),
            "__thread volatile int state[1024]; int bump(void) {return ++state[1023];}",
            &[],
            &[],
            &["-mtls-dialect=gnu2"],
        );
        assert!(readelf_stdout(&["-Wr"], &dso).contains("R_X86_64_TLSDESC"));
    }
    let exe = program(
        &mut t,
        &format!("{list}\nint main(void) {{ check_tls(); puts(\"base TLS checked\"); return 0; }}"),
        &[],
        &[],
    );
    let output = run(&t, &exe, Some(&audit), false);
    assert_eq!(output.stdout, b"base TLS checked\n");
    assert_eq!(output.stderr, b"auditor TLS checked\n");
}

#[test]
fn tst_dlopen_auditdup() {
    let mut t = TestDir::new();
    let audit = module(
        &mut t,
        "dup-audit.so",
        r#"
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
unsigned int la_version(unsigned int version) {return version;}
static int watched;
unsigned int la_objopen(struct link_map *map, Lmid_t ns, uintptr_t *cookie) {
    if (ns == LM_ID_BASE && strstr(map->l_name, "watched.so")) watched = 1;
    return 0;
}
void la_activity(uintptr_t *cookie, unsigned int activity) {
    if (!watched || activity != LA_ACT_CONSISTENT) return;
    watched = 0;
    void *handle = dlmopen(LM_ID_BASE, "helper.so", RTLD_NOW);
    if (!handle) {fputs(dlerror(), stderr); abort();}
    int (*value)(void) = dlsym(handle, "value");
    if (!value || value() != 42 || dlclose(handle)) abort();
    dprintf(2, "nested lookup\n");
}
"#,
        &[],
        &[],
    );
    let helper = module(&mut t, "helper.so", "int value(void) {return 42;}", &[], &[]);
    module(
        &mut t,
        "watched.so",
        r#"
#include <stdio.h>
int value(void);
int state;
__attribute__((constructor)) static void setup(void) {state += value();}
__attribute__((destructor)) static void cleanup(void) {puts("closed");}
"#,
        &[&helper],
        &[],
    );
    let exe = program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *first = dlopen("watched.so", RTLD_NOW);
    void *second = dlopen("watched.so", RTLD_NOW);
    if (!first || first != second) return 1;
    int *state = dlsym(second, "state");
    if (!state || *state != 42 || dlclose(first) || dlclose(second)) return 2;
    return 0;
}
"#,
        &[],
        &[],
    );
    let out = run(&t, &exe, Some(&audit), false);
    assert_eq!(out.stdout, b"closed\n");
    assert_eq!(out.stderr, b"nested lookup\n");
}
