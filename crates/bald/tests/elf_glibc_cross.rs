//! Cross-architecture glibc loader cases against Bald-linked programs and DSOs.
#![cfg(target_os = "linux")]

use bald_test_support_base::cross::Cross;
use bald_test_support_cross_tools::aarch64_glibc;

fn arm() -> Option<Cross> {
    Cross::glibc::<false>(
        "arm-linux-gnueabihf-",
        &["qemu-arm-static", "qemu-arm"],
        "/usr/arm-linux-gnueabihf",
        "skipping: ARM TLSDESC check: cross compiler, glibc or QEMU unavailable",
    )
}

fn arm_tlsdesc(local: bool, bind_now: bool) {
    let Some(t) = arm() else { return };
    let visibility = if local { "static" } else { "" };
    t.write("slot.c", &format!("{visibility} volatile __thread int value = 41;\nint getfoo(void) {{return ++value;}}"));
    t.cc(&[
        "-fPIC",
        "-mtls-dialect=gnu2",
        "-shared",
        "slot.c",
        "-Wl,-soname,slot.so",
        if bind_now { "-Wl,-z,now" } else { "-Wl,-z,lazy" },
        "-o",
        "slot.so",
    ]);
    let relocs = t.readelf(&["-r"], "slot.so");
    assert!(relocs.contains("R_ARM_TLS_DESC"), "{relocs}");
    t.write("main.c", "#include <stdio.h>\nint getfoo(void); int main(void) {printf(\"%d\\n\", getfoo());}");
    t.cc(&["main.c", "./slot.so", "-o", "main"]);
    let (log, code) = t.run("main", &[("LD_BIND_NOW", "1")]);
    assert_eq!(code, Some(0), "{log}");
    assert_eq!(log, "42\n");
}

#[test]
fn tst_armtlsdescloc() {
    arm_tlsdesc(true, false);
}

#[test]
fn tst_armtlsdescextlazy() {
    arm_tlsdesc(false, false);
}

#[test]
fn tst_armtlsdescextnow() {
    arm_tlsdesc(false, true);
}

fn aarch64_ifunc(global: bool, feature: bool) {
    let Some(t) = aarch64_glibc() else { return };
    let binding = if global { "" } else { "static" };
    t.write(
        "main.c",
        &format!(
            "#define BINDING {binding}\n#define FEATURE {}\n{}",
            u8::from(feature),
            r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/ifunc.h>

#ifndef HWCAP2_POE
#define HWCAP2_POE (1UL << 63)
#endif
static uint64_t first, values[2], size;
static int absent(void) {return 2;}
static int present(void) {return 1;}
static int (*resolve(uint64_t hwcap, const __ifunc_arg_t *arg))(void) {
    first = hwcap;
    if (hwcap & _IFUNC_ARG_HWCAP) {
        size = arg->_size;
        values[0] = arg->_hwcap;
        values[1] = arg->_hwcap2;
    }
    return (FEATURE && !(values[1] & HWCAP2_POE)) ? absent : present;
}
BINDING int indirect(void) __attribute__((ifunc("resolve")));
int main(void) {
    unsigned long hwcap = getauxval(AT_HWCAP), hwcap2 = getauxval(AT_HWCAP2);
    int expected = FEATURE && !(hwcap2 & HWCAP2_POE) ? 2 : 1;
    if (indirect() != expected) return 1;
    if (!(first & _IFUNC_ARG_HWCAP) || (uint32_t)first != (uint32_t)hwcap) return 2;
    /* The resolver argument block can be shorter than the compiler's header. */
    if (size < 3 * sizeof(unsigned long) || values[0] != hwcap || values[1] != hwcap2) return 3;
    puts("IFUNC arguments");
    return 0;
}
"#
        ),
    );
    t.cc(&["-fPIE", "-pie", "main.c", "-Wl,-z,now", "-o", "main"]);
    let relocs = t.readelf(&["-r"], "main");
    assert!(relocs.contains("R_AARCH64_IRELATIVE"), "{relocs}");
    t.expect("main", "IFUNC arguments\n");
}

#[test]
fn tst_ifunc_arg_1() {
    aarch64_ifunc(true, false);
}

#[test]
fn tst_ifunc_arg_2() {
    aarch64_ifunc(false, false);
}

#[test]
fn tst_ifunc_arg_4() {
    aarch64_ifunc(true, true);
}

#[test]
fn tst_ifunc_arg_3() {
    let Some(t) = aarch64_glibc() else { return };
    t.write(
        "hwcap.c",
        r#"
#include <stdint.h>
#include <stdio.h>
#include <sys/ifunc.h>
#ifdef _IFUNC_HWCAP_MAX
int main(void) {
    unsigned long words[] = {0, 11, 22, 33, 44};
    for (unsigned count = 0; count <= 4; ++count) {
        words[0] = sizeof(uint64_t) * (count + 1);
        for (unsigned index = 0; index <= 5; ++index) {
            unsigned expected = index && index <= count ? words[index] : 0;
            if (__ifunc_hwcap(index, _IFUNC_ARG_HWCAP, words) != expected) return 1;
            if (__ifunc_hwcap(index, 99, NULL) != (index == 1 ? 99 : 0)) return 2;
        }
    }
    puts("IFUNC bounds");
    return 0;
}
#else
int main(void) {return 77;}
#endif
"#,
    );
    t.cc(&["hwcap.c", "-o", "main"]);
    let (log, code) = t.run("main", &[]);
    if code == Some(77) {
        eprintln!("skipping: IFUNC argument bounds: glibc sys/ifunc.h lacks __ifunc_hwcap");
    } else {
        assert_eq!(code, Some(0), "{log}");
        assert_eq!(log, "IFUNC bounds\n");
    }
}

#[test]
fn tst_vpcs() {
    let Some(t) = aarch64_glibc() else { return };
    const VECTOR: &str = "typedef unsigned long long Vec __attribute__((vector_size(16)));\n";
    t.write(
        "callee.c",
        &format!(
            "{VECTOR}__attribute__((aarch64_vector_pcs)) Vec add(Vec a, Vec b, Vec c, Vec d) {{return a + b + c + d;}}"
        ),
    );
    t.cc(&["-fPIC", "-shared", "callee.c", "-Wl,-soname,callee.so,-z,lazy", "-o", "callee.so"]);
    t.write(
        "caller.c",
        &format!(
            "{VECTOR}{}",
            r#"
#include <stdio.h>
__attribute__((aarch64_vector_pcs)) Vec add(Vec, Vec, Vec, Vec);
int main(void) {
    for (int i = 0; i < 2; ++i) {
        Vec actual = add((Vec){1, 100}, (Vec){2, 200}, (Vec){4, 400}, (Vec){8, 800});
        if (actual[0] != 15 || actual[1] != 1500) return 1;
    }
    puts("variant PCS");
    return 0;
}
"#
        ),
    );
    t.cc(&["caller.c", "./callee.so", "-Wl,-z,lazy", "-o", "main"]);
    let symbols = t.readelf(&["-s"], "callee.so");
    assert!(symbols.lines().any(|line| line.contains("VARIANT_PCS") && line.ends_with("add")), "{symbols}");
    let dynamic = t.readelf(&["-d"], "main");
    assert!(dynamic.contains("AARCH64_VARIANT_PCS"), "{dynamic}");
    t.expect("main", "variant PCS\n");
}

#[test]
fn tst_tlsdesc_pac() {
    let Some(t) = aarch64_glibc() else { return };
    t.write(
        "tls.c",
        r#"
#include <unwind.h>
__thread volatile int value[1024];
static _Unwind_Reason_Code visit(struct _Unwind_Context *context, void *arg) {
    if (_Unwind_GetIP(context)) ++*(int *)arg;
    return _URC_NO_REASON;
}
int bump(void) {
    int current = ++value[1023], frames = 0;
    _Unwind_Backtrace(visit, &frames);
    return frames >= 3 ? current : -1;
}
"#,
    );
    t.cc(&["-fPIC", "-shared", "-mbranch-protection=pac-ret", "tls.c", "-Wl,-soname,tls.so", "-o", "tls.so"]);
    assert!(t.readelf(&["-r"], "tls.so").contains("R_AARCH64_TLSDESC"));
    let frames = t.view("readelf", &["--debug-dump=frames"], "tls.so");
    assert!(frames.contains("DW_CFA_AARCH64_negate_ra_state"), "{frames}");
    t.write(
        "main.c",
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    void *handle = dlopen("tls.so", RTLD_LAZY);
    if (!handle) return 1;
    int (*bump)(void) = dlsym(handle, "bump");
    if (!bump || bump() != 1 || bump() != 2) return 2;
    puts("unwound TLS allocation");
    return dlclose(handle);
}
"#,
    );
    t.cc(&["main.c", "-mbranch-protection=pac-ret", "-o", "main"]);
    t.expect("main", "unwound TLS allocation\n");
}

fn s390_variant(mode: &str) {
    let Some(t) = Cross::glibc::<false>(
        "s390x-linux-gnu-",
        &["qemu-s390x-static", "qemu-s390x"],
        "/usr/s390x-linux-gnu",
        "skipping: s390x PLT check: cross compiler, glibc or QEMU unavailable",
    ) else {
        return;
    };
    t.write(
        "double.S",
        r#"
.text
.globl double_r0
.type double_r0,@function
double_r0:
    agr %r0,%r0
    br %r14
.size double_r0,.-double_r0
.section .note.GNU-stack,"",@progbits
"#,
    );
    t.cc(&["-fPIC", "-shared", "double.S", "-Wl,-soname,double.so,-z,lazy", "-o", "double.so"]);
    t.write(
        "trampoline.S",
        r#"
.text
.globl trampoline
.type trampoline,@function
trampoline:
    lgr %r0,%r2
    stg %r14,112(%r15)
    aghi %r15,-160
    brasl %r14,double_r0@plt
    aghi %r15,160
    lg %r14,112(%r15)
    lgr %r2,%r0
    br %r14
.size trampoline,.-trampoline
.section .note.GNU-stack,"",@progbits
"#,
    );
    t.write(
        "main.c",
        r#"
#include <stdio.h>
unsigned long trampoline(unsigned long);
int main(void) {
    unsigned long unbound = trampoline(0x11223344556677UL);
    unsigned long bound = trampoline(0x775544332211UL);
    if (unbound != 0x22446688aacceeUL || bound != 0xeeaa88664422UL) return 1;
    puts("r0 preserved");
    return 0;
}
"#,
    );
    t.cc(&["main.c", "trampoline.S", "./double.so", "-Wl,-z,lazy", "-o", "main"]);
    let audit = t.path("audit.so");
    let env = match mode {
        "audit" => {
            t.write(
                "audit.c",
                "#define _GNU_SOURCE\n#include <link.h>\n#include <unistd.h>\nunsigned int la_version(unsigned int v) {write(2,\"audit\\n\",6);return v;}",
            );
            t.cc(&["-fPIC", "-shared", "audit.c", "-o", "audit.so"]);
            vec![("LD_AUDIT", audit.to_str().unwrap())]
        }
        "profile" => vec![("LD_PROFILE", "double.so"), ("LD_PROFILE_OUTPUT", t.dir.path().to_str().unwrap())],
        _ => Vec::new(),
    };
    let (out, code) = t.run("main", &env);
    assert_eq!(code, Some(0), "{out}");
    assert!(out.starts_with("r0 preserved\n"), "{out}");
    if mode == "audit" {
        assert!(out.contains("audit\n"), "{out}");
    }
    if mode == "profile" {
        assert!(t.path("double.so.profile").metadata().unwrap().len() > 0);
    }
}

#[test]
fn tst_dl_runtime_resolve_noaudit() {
    s390_variant("none");
}

#[test]
fn tst_dl_runtime_resolve_audit() {
    s390_variant("audit");
}

#[test]
fn tst_dl_runtime_profile_noaudit() {
    s390_variant("profile");
}

fn aarch64_audit(aggregate: bool) {
    let Some(t) = aarch64_glibc() else { return };
    let types = r#"
struct Large {unsigned long word[32];};
struct Large aggregate(unsigned long, unsigned long, unsigned long);
#define FP_ARGS(T) T a, T b, T c, T d, T e, T f, T g, T h
float sum_float(FP_ARGS(float));
double sum_double(FP_ARGS(double));
long double sum_long(FP_ARGS(long double));
"#;
    t.write("tests.h", types);
    t.write(
        "callee.c",
        r#"
#include "tests.h"
struct Large aggregate(unsigned long a, unsigned long b, unsigned long c) {
    struct Large r;
    for (int i = 0; i < 32; ++i) r.word[i] = a + i*b + i*i*c;
    return r;
}
#define DEFINE(T, NAME) T NAME(FP_ARGS(T)) {return a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h;}
DEFINE(float, sum_float)
DEFINE(double, sum_double)
DEFINE(long double, sum_long)
"#,
    );
    t.cc(&["-fPIC", "-shared", "callee.c", "-Wl,-soname,callee.so", "-o", "callee.so"]);
    t.write(
        "audit.c",
        r#"
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
unsigned int la_version(unsigned int v) {return v;}
unsigned int la_objopen(struct link_map *map, Lmid_t ns, uintptr_t *cookie) {
    return LA_FLG_BINDFROM | LA_FLG_BINDTO;
}
Elf64_Addr la_aarch64_gnu_pltenter(Elf64_Sym *sym, unsigned int n, uintptr_t *from, uintptr_t *to,
    La_aarch64_regs *regs, unsigned int *flags, const char *name, long *frame) {
    if (!strcmp(name, "aggregate")) {
        if (regs->lr_xreg[0] != 7 || regs->lr_xreg[1] != 3 || regs->lr_xreg[2] != 5 || !regs->lr_xreg[8]) abort();
    } else if (!strcmp(name, "sum_float")) {
        for (int i = 0; i < 8; ++i) if (regs->lr_vreg[i].s != i + 1) abort();
    } else if (!strcmp(name, "sum_double")) {
        for (int i = 0; i < 8; ++i) if (regs->lr_vreg[i].d != i + 1) abort();
    } else if (!strcmp(name, "sum_long")) {
        for (int i = 0; i < 8; ++i) if (regs->lr_vreg[i].q != i + 1) abort();
    } else return sym->st_value;
    dprintf(2, "enter %s\n", name);
    *frame = 0;
    asm volatile ("eor v0.16b,v0.16b,v0.16b\n\teor v1.16b,v1.16b,v1.16b" ::: "v0", "v1");
    return sym->st_value;
}
unsigned int la_aarch64_gnu_pltexit(Elf64_Sym *sym, unsigned int n, uintptr_t *from, uintptr_t *to,
    const La_aarch64_regs *in, La_aarch64_retval *out, const char *name) {
    if (!strcmp(name, "sum_float") && out->lrv_vreg[0].s != 204) abort();
    if (!strcmp(name, "sum_double") && out->lrv_vreg[0].d != 204) abort();
    if (!strcmp(name, "sum_long") && out->lrv_vreg[0].q != 204) abort();
    if (!strcmp(name, "aggregate") || !strncmp(name, "sum_", 4)) dprintf(2, "exit %s\n", name);
    return 0;
}
"#,
    );
    t.cc(&["-fPIC", "-shared", "audit.c", "-o", "audit.so"]);
    t.write(
        "main.c",
        &format!(
            "#define AGGREGATE {}\n{}",
            u8::from(aggregate),
            r#"
#include "tests.h"
#include <stdio.h>
int main(void) {
#if AGGREGATE
    struct Large result = aggregate(7, 3, 5);
    for (int i = 0; i < 32; ++i) if (result.word[i] != 7 + i*3 + i*i*5) return 1;
#else
    if (sum_float(1,2,3,4,5,6,7,8) != 204) return 2;
    if (sum_double(1,2,3,4,5,6,7,8) != 204) return 3;
    if (sum_long(1,2,3,4,5,6,7,8) != 204) return 4;
#endif
    puts("ABI preserved");
    return 0;
}
"#
        ),
    );
    t.cc(&["main.c", "./callee.so", "-Wl,-z,lazy", "-o", "main"]);
    let audit = t.path("audit.so");
    let (log, code) = t.run("main", &[("LD_AUDIT", audit.to_str().unwrap())]);
    assert_eq!(code, Some(0), "{log}");
    assert!(log.starts_with("ABI preserved\n"), "{log}");
    let functions: &[_] = if aggregate { &["aggregate"] } else { &["sum_float", "sum_double", "sum_long"] };
    for name in functions {
        assert!(log.contains(&format!("enter {name}\n")) && log.contains(&format!("exit {name}\n")), "{log}");
    }
}

#[test]
fn tst_audit26() {
    aarch64_audit(true);
}

#[test]
fn tst_audit27() {
    aarch64_audit(false);
}

fn powerpc() -> Option<Cross> {
    Cross::glibc::<false>(
        "powerpc64le-linux-gnu-",
        &["qemu-ppc64le-static", "qemu-ppc64le"],
        "/usr/powerpc64le-linux-gnu",
        "skipping: PowerPC64 glibc check: cross compiler, glibc or QEMU unavailable",
    )
}

fn ppc_tls_ifunc(static_link: bool) {
    let Some(t) = powerpc() else { return };
    t.write(
        "main.c",
        r#"
#include <stdio.h>
static __thread int var = 42;
static int *resolver_address;
static int *access_tls(void) {return &var;}
static int *(*resolve(void))(void) {
    resolver_address = &var;
    return access_tls;
}
int *indirect(void) __attribute__((ifunc("resolve")));
int main(void) {
    int *address = indirect();
    if (!resolver_address || resolver_address != address || address != &var || *address != 42) return 1;
    puts("IFUNC TLS");
    return 0;
}
"#,
    );
    let flag = if static_link { "-static" } else { "-pie" };
    t.cc(&["-fPIE", flag, "main.c", "-Wl,-z,now", "-o", "main"]);
    let symbols = t.readelf(&["-s"], "main");
    assert!(symbols.lines().any(|line| line.contains("IFUNC") && line.ends_with("indirect")), "{symbols}");
    t.expect("main", "IFUNC TLS\n");
}

#[test]
fn tst_tlsifunc() {
    ppc_tls_ifunc(false);
}

#[test]
fn tst_tlsifunc_static() {
    ppc_tls_ifunc(true);
}

#[test]
fn tst_tlsopt_powerpc() {
    let Some(t) = powerpc() else { return };
    t.write(
        "tls.c",
        r#"
__thread int slot = 41;
int get_slot(void) {return ++slot;}
"#,
    );
    t.cc(&["-fPIC", "-shared", "tls.c", "-Wl,-soname,tls.so", "-o", "tls.so"]);
    let relocations = t.readelf(&["-r"], "tls.so");
    assert!(relocations.contains("R_PPC64_DTPMOD64") && relocations.contains("__tls_get_addr"), "{relocations}");
    t.write("main.c", "#include <stdio.h>\nint get_slot(void); int main(void) {int n=get_slot();printf(\"%d\\n\",n);}");
    t.cc(&["main.c", "./tls.so", "-o", "main"]);
    t.expect("main", "42\n");
}

fn powerpc_cache(static_link: bool, dynamic_load: bool) {
    let Some(t) = powerpc() else { return };
    let module = r#"
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <sys/auxv.h>
#include <unistd.h>
#include <string.h>
int verify(int *error) {
    errno = *error;
    unsigned long aux = getauxval(AT_DCACHEBSIZE);
    *error = errno;
    long queried = sysconf(_SC_LEVEL1_DCACHE_LINESIZE);
    if (!aux) return 77;
    // Some emulators advertise the cache geometry via auxv but not sysconf.
    unsigned char buffer[1024] __attribute__((aligned(512)));
    memset(buffer, 1, sizeof buffer);
    asm volatile("dcbz 0,%0" :: "r"(buffer + 512) : "memory");
    unsigned count = 0;
    for (unsigned i = 0; i < sizeof buffer; ++i) count += buffer[i] == 0;
    if (aux != count || (queried > 0 && aux != (unsigned long)queried)) {
        fprintf(stderr, "auxv cache line %lu, sysconf %ld, dcbz %u\n", aux, queried, count);
        return 1;
    }
    return 0;
}
"#;
    t.write("cache.c", module);
    if dynamic_load || !static_link {
        t.cc(&["-fPIC", "-shared", "cache.c", "-Wl,-soname,cache.so", "-o", "cache.so"]);
    }
    t.write(
        "main.c",
        &format!(
            "#define DLOPEN {}\n{}",
            u8::from(dynamic_load),
            r#"
#include <dlfcn.h>
#include <errno.h>
#include <stdio.h>
#if !DLOPEN
int verify(int *);
#endif
int main(void) {
#if DLOPEN
    void *handle = dlopen("cache.so", RTLD_LAZY | RTLD_LOCAL);
    if (!handle) {fputs(dlerror(), stderr); return 1;}
    int (*verify)(int *) = dlsym(handle, "verify");
    if (!verify) return 2;
#endif
    int result = verify(&errno);
#if DLOPEN
    if (dlclose(handle)) return 3;
#endif
    if (result == 0) puts("cache line verified");
    return result;
}
"#
        ),
    );
    let mode = if static_link { "-static" } else { "-pie" };
    let mut args = vec!["main.c", mode];
    if !dynamic_load {
        args.push(if static_link { "cache.c" } else { "./cache.so" });
    }
    args.extend(["-o", "main"]);
    t.cc(&args);
    let (log, code) = t.run("main", &[]);
    if code == Some(77) {
        eprintln!("skipping: PowerPC cache check: virtual CPU does not report cache geometry");
    } else {
        assert_eq!(code, Some(0), "{log}");
        assert_eq!(log, "cache line verified\n");
    }
}

#[test]
fn tst_cache_ppc() {
    powerpc_cache(false, false);
}

#[test]
fn tst_cache_ppc_static() {
    powerpc_cache(true, false);
}

#[test]
fn tst_cache_ppc_static_dlopen() {
    powerpc_cache(true, true);
}

fn i386_glibc() -> Option<Cross> {
    Cross::glibc::<false>(
        "i686-linux-gnu-",
        &["qemu-i386-static", "qemu-i386"],
        "/usr/i686-linux-gnu",
        "skipping: i386 glibc check: cross compiler, glibc or QEMU unavailable",
    )
}

#[test]
fn check_gnu_tls() {
    use bald_test_support_base::cross::sysroot_path;
    use bald_test_support_base::elf_tools::readelf_stdout;

    let Some(t) = i386_glibc() else { return };
    let libc = sysroot_path(t.sysroot).join("lib/libc.so.6");
    let versions = readelf_stdout(&["-WV"], &libc);
    if versions.contains("GLIBC_ABI_GNU_TLS") {
        let definitions = versions.split_once("Version needs section").map_or(versions.as_str(), |pair| pair.0);
        assert!(definitions.lines().any(|line| line.ends_with("Name: GLIBC_ABI_GNU_TLS")), "{definitions}");
    }
    t.write("value.c", "__thread volatile int member = 41; int increment(void) {return ++member;}");
    t.cc(&["-fPIC", "-mtls-dialect=gnu", "-shared", "value.c", "-Wl,-soname,value.so", "-o", "value.so"]);
    let relocs = t.readelf(&["-r"], "value.so");
    assert!(relocs.contains("R_386_TLS_DTPMOD32") && relocs.contains("___tls_get_addr"), "{relocs}");
    t.write("main.c", "#include <stdio.h>\nint increment(void); int main(void) {printf(\"%d\\n\", increment());}");
    t.cc(&["main.c", "./value.so", "-o", "main"]);
    t.expect("main", "42\n");
}

#[test]
fn tst_ld_sse_use() {
    let Some(t) = i386_glibc() else { return };
    t.write(
        "library.c",
        r#"
__attribute__((sseregparm)) float combine(float a, float b, float c) {
    return a * 1.25f + b * 2.0f + c * 4.0f;
}
"#,
    );
    t.cc(&["-fPIC", "-msse2", "-mfpmath=sse", "-shared", "library.c", "-Wl,-soname,fp.so", "-o", "fp.so"]);
    t.write(
        "main.c",
        r#"
#include <stdio.h>
__attribute__((sseregparm)) float combine(float, float, float);
int main(void) {
    if (combine(1.0f, 2.0f, 3.0f) != 17.25f) return 1;
    if (combine(2.0f, 3.0f, 4.0f) != 24.5f) return 2;
    puts("i386 SSE arguments preserved");
    return 0;
}
"#,
    );
    t.cc(&["-msse2", "-mfpmath=sse", "-fplt", "main.c", "./fp.so", "-Wl,-z,lazy", "-o", "main"]);
    let relocations = t.readelf(&["-r"], "main");
    assert!(
        relocations.lines().any(|line| line.contains("R_386_JUMP_SLOT") && line.contains("combine")),
        "{relocations}"
    );
    t.expect("main", "i386 SSE arguments preserved\n");
    let (trace, code) = t.run("main", &[("LD_BIND_NOW", "1")]);
    assert_eq!(code, Some(0), "{trace}");
    assert_eq!(trace, "i386 SSE arguments preserved\n");
}
