//! `&f == &g` for two names of one IFUNC in x86-64 programs, whichever way each address is taken.
//! C requires it. GNU ld and LLD 23 get it wrong in most of these programs, and with `--defsym`
//! LLD's crash.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_drivers::gcc::bald_bin;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

const PROGRAM: &str = r#"
extern int f(void), g(void);
extern void *lib_f(void) __attribute__((weak)), *lib_g(void) __attribute__((weak));
#ifdef WORDS
void *word_f = f, *word_g = g;
#endif
#ifdef __PIE__
#define DIRECT(name, to) __asm__("lea " #name "(%%rip), %0" : "=r"(to))
#else
#define DIRECT(name, to) __asm__("mov $" #name ", %0" : "=r"(to))
#endif
int main(void) {
  void *all[8];
  int n = 0;
  __asm__("mov f@GOTPCREL(%%rip), %0" : "=r"(all[n++]));
  __asm__("mov g@GOTPCREL(%%rip), %0" : "=r"(all[n++]));
#ifdef DIRECT_F
  DIRECT(f, all[n]); n++;
#endif
#ifdef DIRECT_G
  DIRECT(g, all[n]); n++;
#endif
#ifdef WORDS
  all[n++] = word_f;
  all[n++] = word_g;
#endif
  if (lib_f) {
    all[n++] = lib_f();
    all[n++] = lib_g();
  }
  for (int i = 0; i < n; i++)
    if (all[i] != all[0]) return i;
  return ((int (*)(void))all[0])() == 42 && f() == 42 && g() == 42 ? 0 : 99;
}
"#;

const FUNCTIONS: &str = r#"
static int implementation(void) { return 42; }
static void *pick(void) { return implementation; }
int f(void) __attribute__((ifunc("pick")));
#ifdef ALIAS
int g(void) __attribute__((alias("f")));
#endif
"#;

const LIBRARY: &str = r#"
extern int f(void), g(void);
void *lib_f(void) { return f; }
void *lib_g(void) { return g; }
"#;

#[test]
fn every_way_to_take_the_address_of_an_ifunc_agrees_for_all_its_names() {
    skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    let library = t.compile("cc", "library.c", &["-fPIC", "-O1"], LIBRARY);
    t.tool("cc", &["-shared", "-nostdlib", &library, "-o", "libask.so"]);
    let here = format!("-B{}", bald_bin(&t.path(""), &["ld.bfd", "ld.lld"]).display());
    for (code, output) in [("-fno-pie", "-no-pie"), ("-fPIE", "-pie")] {
        for (define, option) in [("-DALIAS", None), ("-DNAMED", Some("-Wl,--defsym=g=f"))] {
            let functions = t.compile("cc", "functions.c", &[code, "-O1", define], FUNCTIONS);
            for uses in
                [&[][..], &["-DDIRECT_F"], &["-DDIRECT_G"], &["-DDIRECT_F", "-DDIRECT_G"], &["-DDIRECT_G", "-DWORDS"]]
            {
                let program = t.compile("cc", "program.c", &[&[code, "-O1"], uses].concat(), PROGRAM);
                for driver in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
                    for ask in [&[][..], &["-rdynamic", "-L.", "-lask", "-Wl,-rpath,$ORIGIN"]] {
                        let base = [here.as_str(), driver, output, &program, &functions, "-o", "program"];
                        t.tool("cc", &[&base[..], option.as_slice(), ask].concat());
                        let status = Command::new(t.path("program")).status().unwrap();
                        assert_eq!(status.code(), Some(0), "{driver} {output} {define} {uses:?} {ask:?}");
                    }
                }
            }
        }
    }
}

const LOCAL_NAME: &str = r#"
static int implementation(void) { return 42; }
static void *pick(void) { return implementation; }
static int f(void) __attribute__((ifunc("pick"), used));
int g(void) __attribute__((alias("f")));
extern void *others(int);
#ifdef __PIE__
#define DIRECT "lea f(%%rip), %0"
#else
#define DIRECT "mov $f, %0"
#endif
static void *word = f;
int main(void) {
  void *mine = word;
#ifdef DIRECT_F
  __asm__(DIRECT : "=r"(mine));
#endif
  if (mine != word) return 1;
  if (mine != others(0)) return 2;
  if (mine != others(1)) return 3;
  return ((int (*)(void))mine)() == 42 && f() == 42 ? 0 : 99;
}
"#;

const OTHER_FILE: &str = r#"
extern int g(void);
static void *word = g;
void *others(int which) {
  void *found = word;
#ifdef DIRECT_G
#ifdef __PIE__
  if (which) __asm__("lea g(%%rip), %0" : "=r"(found));
#else
  if (which) __asm__("mov $g, %0" : "=r"(found));
#endif
#else
  if (which) __asm__("mov g@GOTPCREL(%%rip), %0" : "=r"(found));
#endif
  return found;
}
"#;

#[test]
fn a_file_local_name_of_an_ifunc_has_the_address_of_its_global_name() {
    skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    let here = format!("-B{}", bald_bin(&t.path(""), &["ld.bfd", "ld.lld"]).display());
    for (code, output) in
        [("-fno-pie", "-no-pie"), ("-fPIE", "-pie"), ("-fPIE", "-static-pie"), ("-fno-pie", "-static")]
    {
        for mine in ["-UDIRECT_F", "-DDIRECT_F"] {
            let first = t.compile("cc", "first.c", &[code, "-O1", mine], LOCAL_NAME);
            for theirs in ["-UDIRECT_G", "-DDIRECT_G"] {
                let second = t.compile("cc", "second.c", &[code, "-O1", theirs], OTHER_FILE);
                for driver in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
                    t.tool("cc", &[&here, driver, output, &first, &second, "-o", "program"]);
                    let status = Command::new(t.path("program")).status().unwrap();
                    assert_eq!(status.code(), Some(0), "{driver} {output} {mine} {theirs}");
                }
            }
        }
    }
}

const SHARED: &str = r#"
static int implementation(void) { return 42; }
static void *pick(void) { return implementation; }
int f(void) __attribute__((ifunc("pick")));
int g(void) __attribute__((alias("f")));
extern int hidden_f(void) __attribute__((visibility("hidden"), alias("f")));
extern int hidden_g(void) __attribute__((visibility("hidden"), alias("f")));
void *word_f = f, *word_g = g;
void *exported(int which) { return which ? g : f; }
void *hidden(int which) { return which ? hidden_g : hidden_f; }
"#;

const ASK: &str = r#"
extern int f(void), g(void);
extern void *word_f, *word_g, *exported(int), *hidden(int);
int main(void) {
  if (hidden(0) != hidden(1)) return 1;
  if (exported(0) != exported(1)) return 2;
  if (word_f != word_g) return 3;
  if (f != g) return 4;
  return ((int (*)(void))hidden(0))() == 42 && ((int (*)(void))exported(0))() == 42 && f() == 42 ? 0 : 99;
}
"#;

/// If code computes the address of a hidden name, that is the stub, while the loader resolves the
/// exported names. So these two kinds differ, as with GNU ld and LLD.
#[test]
fn names_of_one_kind_agree_in_a_shared_library() {
    skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    let here = format!("-B{}", bald_bin(&t.path(""), &["ld.bfd", "ld.lld"]).display());
    let library = t.compile("cc", "shared.c", &["-fPIC", "-O1"], SHARED);
    let program = t.compile("cc", "ask.c", &["-fPIC", "-O1"], ASK);
    for driver in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        for binding in [&[][..], &["-Wl,-Bsymbolic"]] {
            t.tool("cc", &[&[&here, driver, "-shared", &library, "-o", "libshared.so"], binding].concat());
            t.tool("cc", &[&program, "libshared.so", "-Wl,-rpath,$ORIGIN", "-o", "program"]);
            let status = Command::new(t.path("program")).status().unwrap();
            assert_eq!(status.code(), Some(0), "{driver} {binding:?}");
        }
    }
}
