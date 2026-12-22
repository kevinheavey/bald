use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{macho_sections, section, symbol_table};
use bald_test_support_macho::macho::{
    Md, can_execute_macho, exit_code, exports_text, have_tools, ld64, llvm_tool, nm_with, objdump, run,
};
use std::{
    path::{Path, PathBuf},
    process::Command,
};

/// `clang++ -std=c++17 -O1` for the host, which knows where libc++ is.
fn host_cxx(t: &Md, name: &str, src: &str) -> PathBuf {
    t.compile(&["clang++"], name, src, &["-std=c++17", "-O1"])
}

/// Link `inputs` into `exe` with the host clang++ (ld64 underneath).
fn clangxx_link(inputs: &[&Path], exe: &Path) {
    Command::new("clang++").args(inputs).arg("-o").arg(exe).checked_as("clang++ link");
}

/// Size of every `__cstring` section in the image at `p`.
fn cstring_bytes(p: &Path) -> u64 {
    let (_, secs) = macho_sections(&std::fs::read(p).unwrap());
    secs.iter().filter(|s| s.name == "__cstring").map(|s| s.size).sum()
}

/// A partial link's output relinks into a program that behaves exactly like
/// one linked directly.
#[test]
fn r_partial_link_output_relinks_and_runs() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let a = t.cc(
        "ra.c",
        r#"
extern int snprintf(char*, unsigned long, const char*, ...);
extern int bvar;
int avar = 7;
static const char msg[] = "abc";
int afunc(int x){ return x * 3 + avar + bvar; }
int alen(void){ char b[16]; snprintf(b, sizeof b, "%s", msg); return (int)(b[0]-'a'); }
"#,
    );
    let b = t.cc(
        "rb.c",
        r"
extern int afunc(int);
extern int alen(void);
int bvar = 11;
static int table[4] = {1,2,3,4};
int main(void){ return afunc(2) + table[2] + alen(); }   /* 24 + 3 + 0 = 27 */
",
    );

    let direct = t.link_ok(&[&a, &b], &sdk.libs());
    let want = exit_code(&direct);
    assert_eq!(want, Some(27), "the direct link is the baseline and must be right first");

    let partial = t.link_to_ok("part.o", &[&a, &b], &["-r"]);
    let (filetype, secs) = macho_sections(&std::fs::read(&partial).unwrap());
    assert_eq!(filetype, 1, "-r must emit MH_OBJECT (filetype 1), not an image");
    assert!(
        secs.iter().any(|s| s.name == "__text") && secs.iter().any(|s| s.name == "__data"),
        "merged object is missing sections: {secs:?}"
    );

    let exe = t.link_ok(&[&partial], &sdk.libs());
    assert_eq!(exit_code(&exe), want, "a program linked through -r behaved differently from one linked directly");
}

/// A section-based relocation stores its target's address in the field, so
/// concatenating sections must move the stored value: every
/// `__compact_unwind` entry from the second object must name its own
/// function.
#[test]
fn r_rebases_section_based_relocation_fields() {
    let Some(t) = Md::with_tools() else { return };
    let a = t.cc("ua.c", "int ua1(int x){ return x+1; }\nint ua2(int x){ return x+2; }\n");
    let b = t.cc("ub.c", "int ub1(int x){ return x+3; }\n");
    let partial = t.link_to_ok("u.o", &[&a, &b], &["-r"]);

    let data = std::fs::read(&partial).unwrap();
    let (_, secs) = macho_sections(&data);
    let cu =
        secs.iter().find(|s| s.name == "__compact_unwind").expect("clang emits __compact_unwind for these functions");
    let text = secs.iter().find(|s| s.name == "__text").expect("no __text");
    // Three functions: three distinct pointers inside the merged __text.
    let n = (cu.size / 32) as usize;
    assert_eq!(n, 3, "expected one compact-unwind entry per function");
    let mut fns: Vec<u64> = (0..n).map(|i| Le::get_at::<u64>(&data, cu.file_offset as usize + i * 32)).collect();
    for &f in &fns {
        assert!(
            f >= text.address && f < text.address + text.size,
            "compact-unwind function pointer {f:#x} is outside merged __text \
             ({:#x}..{:#x}) — the section-based relocation field was not rebased",
            text.address,
            text.address + text.size
        );
    }
    fns.sort();
    fns.dedup();
    assert_eq!(
        fns.len(),
        3,
        "two compact-unwind entries name the same address: the second object's \
         __text offset was not added to the fields it relocates"
    );
}

/// `-r` leaves a common common and an undefined symbol undefined; resolving
/// them is the final link's decision.
#[test]
fn r_leaves_commons_and_undefined_symbols_alone() {
    let Some(t) = Md::with_tools() else { return };
    // -fcommon, or clang emits real definitions and these are duplicates.
    let flags = ["-fcommon", "-O0"];
    let a = t.cc_with(
        "ca.c",
        "int shared;\nextern int elsewhere(void);\nint ca(void){ return shared + elsewhere(); }\n",
        &flags,
    );
    let b = t.cc_with("cb.c", "int shared;\nint cb(void){ return shared; }\n", &flags);
    let partial = t.link_to_ok("c.o", &[&a, &b], &["-r"]);

    let syms = nm_with(&["-a", "-P"], &partial);
    let class = |name: &str| -> Option<char> {
        syms.lines()
            .find(|l| l.split_whitespace().next() == Some(name))
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|c| c.chars().next())
    };
    assert_eq!(class("_shared"), Some('C'), "a common must stay common:\n{syms}");
    assert_eq!(class("_elsewhere"), Some('U'), "an undefined must stay undefined:\n{syms}");
    // ld64's -d defines them, also where lld's ELF grammar ignores -d.
    let defined = t.link_to_ok("d.o", &[&a, &b], &["-r", "-d"]);
    let syms = nm_with(&["-a", "-P"], &defined);
    let shared = syms.lines().find(|l| l.split_whitespace().next() == Some("_shared")).unwrap_or("");
    assert!(!shared.contains(" C ") && !shared.is_empty(), "-d must define commons:\n{syms}");
}

/// Hidden commons must not become public exports after one or more partial
/// links; the largest common copy determines its visibility in either order.
#[test]
fn r_preserves_common_visibility_and_maxima() {
    let Some(t) = Md::with_tools_quiet() else { return };
    let mut definitions = Vec::new();
    for (count, alignment) in [(4, 32), (8, 64)] {
        for private in [false, true] {
            let visibility = if private { "__attribute__((visibility(\"hidden\")))" } else { "" };
            definitions.push(t.cc_with(
                &format!("common_{count}_{private}.c"),
                &format!("{visibility} int secret[{count}] __attribute__((aligned({alignment})));"),
                &["-fcommon"],
            ));
        }
    }
    let caller = t.cc("get.c", "extern int secret[]; int get(void) { return secret[0]; }");
    for (a, b, private) in [(1, 3, true), (1, 2, false), (0, 3, true)] {
        for (a, b) in [(a, b), (b, a)] {
            let inputs: [&Path; 3] = [&caller, &definitions[a], &definitions[b]];
            let direct = t.link_to_ok("direct.dylib", &inputs, &["-dylib"]);
            let partial = t.link_to_ok("part.o", &inputs, &["-r"]);
            let again = t.link_to_ok("again.o", &[&partial], &["-r"]);
            for object in [&partial, &again] {
                let symbols = symbol_table(&std::fs::read(object).unwrap());
                let common = symbols.iter().find(|s| s.name == "_secret").unwrap();
                assert_eq!(common.n_type & 0x10 != 0, private, "{symbols:?}");
                assert_eq!(common.n_type & 0x0e, 0, "common stays undefined");
                assert_eq!(common.n_value, 32, "maximum common size");
                assert!(nm_with(&["-m"], object).contains("(alignment 2^6)"));
                let staged = t.link_to_ok("staged.dylib", &[object], &["-dylib"]);
                for image in [&direct, &staged] {
                    let exports = exports_text(image);
                    let exported = |name| exports.lines().any(|l| l.split_whitespace().last() == Some(name));
                    assert_eq!(exported("_secret"), !private, "{exports}");
                    assert!(exported("_get"), "{exports}");
                }
            }
        }
    }
}

/// Partial links merge weak visibility just like direct links: a public
/// copy exposes the winner, while private and automatically hidden copies
/// together stay hidden. A strong definition keeps its own visibility.
#[test]
fn r_merges_weak_visibility_in_both_orders() {
    let Some(t) = Md::with_tools_quiet() else { return };
    let mut definitions = Vec::new();
    for (index, directive) in [
        ".weak_definition _value",
        ".weak_definition _value\n.private_extern _value",
        ".weak_def_can_be_hidden _value",
        "",
        ".private_extern _value",
    ]
    .iter()
    .enumerate()
    {
        definitions.push(
            t.cc(&format!("visibility_{index}.s"), &format!(".text\n.globl _value\n{directive}\n_value:\n  ret\n")),
        );
    }
    for (a, b, hidden) in
        [(0, 1, false), (0, 2, false), (1, 2, true), (1, 1, true), (2, 2, true), (1, 3, false), (0, 4, true)]
    {
        for (a, b) in [(a, b), (b, a)] {
            let direct = t.link_to_ok("direct.dylib", &[&definitions[a], &definitions[b]], &["-dylib"]);
            let partial = t.link_to_ok("part.o", &[&definitions[a], &definitions[b]], &["-r"]);
            let again = t.link_to_ok("again.o", &[&partial], &["-r"]);
            for object in [&partial, &again] {
                let symbols = nm_with(&["-m"], object);
                let value = symbols
                    .lines()
                    .find(|l| l.ends_with(" _value") && (!l.contains("non-external") || l.contains("private external")))
                    .unwrap();
                assert_eq!(
                    value.contains("private external") || value.contains("automatically hidden"),
                    hidden,
                    "{symbols:?}"
                );
                let staged = t.link_to_ok("staged.dylib", &[object], &["-dylib"]);
                for image in [&direct, &staged] {
                    let exports = exports_text(image);
                    assert_eq!(
                        exports.lines().any(|l| l.split_whitespace().any(|word| word == "_value")),
                        !hidden,
                        "{exports}"
                    );
                }
            }
        }
    }
}

/// A keep annotation on a losing weak copy keeps the selected definition,
/// including after partial links. Strong overrides keep their own policy.
#[test]
fn r_merges_weak_no_dead_strip_annotations() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for target in ["arm64-apple-macos11", "x86_64-apple-macos11"] {
        let arch = target.split('-').next().unwrap();
        let t = Md::new();
        for strong in [false, true] {
            for pinned in [false, true] {
                let retained = pinned && !strong;
                let make =
                    |file, weak, keep| {
                        t.cc_for(target, file, &format!(
                        ".text\n.globl _keep\n.private_extern _keep\n{}{}\n_keep:\nret\n.subsections_via_symbols\n",
                        if weak { ".weak_definition _keep\n" } else { "" },
                        if keep { ".no_dead_strip _keep\n" } else { "" },
                    ))
                    };
                let winner = make("winner.s", !strong, false);
                let other = make("other.s", true, pinned);
                for inputs in [[winner.as_path(), other.as_path()], [other.as_path(), winner.as_path()]] {
                    let direct = t.link_to_ok("direct.dylib", &inputs, &["-arch", arch, "-dylib", "-dead_strip"]);
                    let partial = t.link_to_ok("partial.o", &inputs, &["-arch", arch, "-r"]);
                    let again = t.link_to_ok("again.o", &[&partial], &["-arch", arch, "-r"]);
                    for object in [&partial, &again] {
                        let symbols = nm_with(&["-m"], object);
                        let keep = symbols
                            .lines()
                            .find(|l| {
                                l.ends_with(" _keep") && (!l.contains("non-external") || l.contains("private external"))
                            })
                            .unwrap();
                        assert_eq!(keep.contains("[no dead strip]"), retained, "{symbols}");
                        let staged = t.link_to_ok("staged.dylib", &[object], &["-arch", arch, "-dylib", "-dead_strip"]);
                        for image in [&direct, &staged] {
                            let symbols = nm_with(&["-m"], image);
                            assert_eq!(symbols.lines().any(|l| l.ends_with(" _keep")), retained, "{symbols}");
                        }
                    }
                    let reference = t.path("reference.dylib");
                    Command::new(ld64())
                        .args(["-arch", arch, "-platform_version", "macos", "11", "11", "-dylib", "-dead_strip"])
                        .args(inputs)
                        .arg("-o")
                        .arg(&reference)
                        .checked_as("ld64 retention");
                    assert_eq!(nm_with(&["-m"], &reference).lines().any(|l| l.ends_with(" _keep")), retained);
                }
            }
        }
    }
}

/// Two strong definitions of one name are an error under -r, as in ld64.
#[test]
fn r_rejects_duplicate_definitions() {
    let Some(t) = Md::with_tools() else { return };
    let a = t.cc("da.c", "int dup(void){ return 1; }\n");
    let b = t.cc("db.c", "int dup(void){ return 2; }\n");
    let (_, out) = t.link_to("d.o", &[&a, &b], &["-r"]);
    assert!(!out.status.success(), "-r accepted two definitions of _dup");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("duplicate symbol") && err.contains("_dup"),
        "unhelpful error for a duplicate under -r: {err}"
    );
}

/// ld64 -r makes a private extern definition static unless
/// `-keep_private_externs`, so two partial objects may each hide their own
/// definition of one name; the relocation that names it follows.
#[test]
fn r_makes_private_externs_static() {
    let Some(t) = Md::with_tools() else { return };
    let hidden = |name: &str, value: u32| {
        t.cc(
            name,
            &format!(
                ".text\n.globl _h\n.private_extern _h\n_h:\n  mov w0, #{value}\n  ret\n\
                 .globl _f{value}\n_f{value}:\n  b _h\n.subsections_via_symbols\n"
            ),
        )
    };
    let a = t.link_to_ok("a.o", &[&hidden("ha.s", 1)], &["-r", "-arch", "arm64"]);
    let b = t.link_to_ok("b.o", &[&hidden("hb.s", 2)], &["-r", "-arch", "arm64"]);
    let symbols = nm_with(&["-m"], &a);
    assert!(symbols.contains("non-external (was a private external) _h"), "{symbols}");
    let calls = objdump(&["-d", "-r"], &a);
    assert!(
        (calls.lines()).any(|l| l.contains("ARM64_RELOC_BRANCH26") && l.split_whitespace().last() == Some("_h")),
        "{calls}"
    );
    t.link_to_ok("ab.dylib", &[&a, &b], &["-arch", "arm64", "-dylib", "-undefined", "dynamic_lookup"]);
    let kept = t.link_to_ok("k.o", &[&hidden("hk.s", 3)], &["-r", "-arch", "arm64", "-keep_private_externs"]);
    let symbols = nm_with(&["-m"], &kept);
    assert!(symbols.contains("private external _h"), "{symbols}");
    assert!(!symbols.contains("(was a private external) _h"), "{symbols}");
}

/// Partial output preserves self-contained DWARF and rebases its section references.
#[test]
fn r_preserves_dwarf_for_self_contained_relinking() {
    let Some(t) = Md::with_tools() else { return };
    let a = t.cc_with("ga.c", "int ga(int x){ return x + 1; }\n", &["-g", "-O1"]);
    let b = t.cc_with("gb.c", "int gb(int x){ return x + 2; }\n", &["-g", "-O1"]);
    let (_, in_secs) = macho_sections(&std::fs::read(&a).unwrap());
    assert!(
        in_secs.iter().any(|s| s.segment == "__DWARF"),
        "clang -g produced no __DWARF; this test needs debug inputs"
    );

    let partial = t.link_to_ok("g.o", &[&a, &b], &["-r"]);
    let (_, secs) = macho_sections(&std::fs::read(&partial).unwrap());
    let dwarf: Vec<_> = secs.iter().filter(|s| s.segment == "__DWARF").collect();
    assert!(dwarf.iter().any(|section| section.name == "__debug_info"), "-r lost its compilation units: {dwarf:?}");
    assert!(secs.iter().any(|s| s.name == "__text"), "partial output lost its code");
    let symbols = symbol_table(&std::fs::read(&partial).unwrap());
    assert_eq!(symbols.iter().filter(|symbol| symbol.n_type == 0x66).count(), 2);
    std::fs::remove_file(a).unwrap();
    std::fs::remove_file(b).unwrap();
    Command::new("llvm-dwarfdump")
        .arg("--verify")
        .arg(&partial)
        .checked_as("partial DWARF verification after removing inputs");
}

/// Weak definitions that lose the merge are left out of a `-r` output
/// entirely (not merely marked dead), so the final link is not bloated
/// whether or not it dead-strips.
#[test]
fn r_leaves_out_losing_weak_definitions() {
    bald_test_support_host_tools::skip_unless!(can_execute_macho(), "skipping: not a macOS arm64 host");
    let t = Md::new();
    // Each TU instantiates the same templates, so each emits its own weak copy.
    let mut objs: Vec<PathBuf> = (1..=6)
        .map(|i| {
            host_cxx(
                &t,
                &format!("wd{i}.cpp"),
                &format!(
                    "#include <vector>\n#include <string>\n#include <map>\n\
                     template <class T> struct Box {{\n\
                       std::vector<T> v; std::map<std::string,T> m;\n\
                       void add(T x){{ v.push_back(x); m[std::to_string(v.size())] = x; }}\n\
                       T sum() const {{ T s{{}}; for (auto& e : v) s += e; \
                         for (auto& p : m) s += p.second; return s; }}\n\
                     }};\n\
                     int f{i}(int n){{ Box<int> b; Box<double> d;\n\
                       for(int k=0;k<n;k++){{ b.add(k); d.add(k*1.5); }}\n\
                       return b.sum() + (int)d.sum(); }}\n"
                ),
            )
        })
        .collect();
    objs.push(host_cxx(
        &t,
        "wdmain.cpp",
        "#include <cstdio>\n\
         int f1(int),f2(int),f3(int),f4(int),f5(int),f6(int);\n\
         int main(){ int s=f1(3)+f2(3)+f3(3)+f4(3)+f5(3)+f6(3); printf(\"%d\\n\", s); return 0; }\n",
    ));
    let refs: Vec<&Path> = objs.iter().map(PathBuf::as_path).collect();

    let partial = t.link_to_ok("wd.o", &refs, &["-r"]);

    // No -dead_strip: the duplicates must already be absent.
    let via_r = t.path("wd_via_r");
    let direct = t.path("wd_direct");
    clangxx_link(&[&partial], &via_r);
    clangxx_link(&refs, &direct);
    let n_r = std::fs::metadata(&via_r).unwrap().len();
    let n_direct = std::fs::metadata(&direct).unwrap().len();

    assert_eq!(run(&via_r).stdout, run(&direct).stdout, "the program linked through -r printed something else");

    // 1.15x leaves room for per-atom alignment padding; the failure measured
    // 1.80x.
    assert!(
        n_r as f64 <= n_direct as f64 * 1.15,
        "linking through -r produced {n_r} bytes against {n_direct} for a direct link \
         ({:.2}x): the weak definitions that lost the merge are still being placed",
        n_r as f64 / n_direct as f64,
    );

    // The merged object itself, since the executable is dominated by libc++:
    // with the duplicates gone its __text is close to ONE TU's, not six.
    let text_size = |p: &Path| section(&std::fs::read(p).unwrap(), "__text").expect("no __text").size;
    let text = text_size(&partial);
    let one_tu = text_size(&objs[0]);
    assert!(
        text < one_tu * 3,
        "merged __text is {text} bytes against {one_tu} for a single translation unit \
         — six near-identical copies suggest none of the duplicates were dropped"
    );
}

/// `-r` drops the LSDAs of the unwind records it removed, but none a live
/// function needs: this throws and catches through the surviving copies.
#[test]
fn r_drops_orphaned_exception_tables_but_no_live_ones() {
    bald_test_support_host_tools::skip_unless!(can_execute_macho(), "skipping: not a macOS arm64 host");
    let t = Md::new();
    std::fs::write(
        t.path("eh.h"),
        "#pragma once\n#include <stdexcept>\n#include <string>\n#include <vector>\n\
         template <class T> T risky(T v) {\n\
           std::vector<T> guard;              /* forces cleanup unwinding */\n\
           guard.push_back(v);\n\
           if (v > 100) throw std::runtime_error(\"too big\");\n\
           return guard[0] * 2;\n\
         }\n\
         template <class T> T guarded(T v) {\n\
           try { return risky<T>(v); }\n\
           catch (const std::runtime_error&) { return -1; }\n\
         }\n",
    )
    .unwrap();
    let mut objs: Vec<PathBuf> = (1..=4)
        .map(|i| {
            host_cxx(
                &t,
                &format!("eh{i}.cpp"),
                &format!(
                    "#include \"eh.h\"\n\
                     int g{i}(int v){{ return guarded<int>(v) + (int)guarded<double>(v); }}\n\
                     int t{i}(int v){{ try {{ return risky<int>(v); }}\n\
                       catch (const std::exception&) {{ return -7; }} }}\n"
                ),
            )
        })
        .collect();
    objs.push(host_cxx(
        &t,
        "ehmain.cpp",
        "#include <cstdio>\n#include \"eh.h\"\n\
         int g1(int),g2(int),g3(int),g4(int),t1(int),t2(int),t3(int),t4(int);\n\
         int main(){\n\
           int a = g1(5)+g2(5)+g3(5)+g4(5);           /* 4*(10+10)  =  80 */\n\
           int b = g1(200)+g2(200)+g3(200)+g4(200);   /* 4*(-1+-1)  =  -8 */\n\
           int c = t1(999)+t2(999)+t3(999)+t4(999);   /* 4*-7       = -28 */\n\
           int d = t1(3);                             /*               6 */\n\
           printf(\"%d %d %d %d\\n\", a,b,c,d);\n\
           return (a==80 && b==-8 && c==-28 && d==6) ? 42 : 1; }\n",
    ));
    let refs: Vec<&Path> = objs.iter().map(PathBuf::as_path).collect();

    let lsdas = |p: &Path| -> usize { nm_with(&["-a"], p).lines().filter(|l| l.contains("GCC_except_table")).count() };
    let total_in: usize = refs.iter().map(|p| lsdas(p)).sum();
    assert!(total_in >= 8, "inputs carry only {total_in} exception tables; test needs more");

    let partial = t.link_to_ok("eh.o", &refs, &["-r"]);

    // ld64's own -r on the same inputs is the oracle for how many remain.
    let kept = lsdas(&partial);
    let reference = t.path("eh_ref.o");
    let ld = Command::new("ld").arg("-r").args(&refs).arg("-o").arg(&reference).output().unwrap();
    if ld.status.success() {
        let want = lsdas(&reference);
        assert!(
            kept <= want,
            "-r kept {kept} of {total_in} exception tables where ld64 keeps {want}; \
             the ones belonging to definitions it left out should have gone too"
        );
    }
    assert!(
        kept < total_in,
        "-r kept all {total_in} exception tables, so none of the ones belonging to \
         definitions it left out were removed"
    );

    // A missing LSDA aborts at throw time rather than failing the link.
    let exe = t.path("eh_exe");
    Command::new("clang++").input_output(&partial, &exe).checked_as("clang++");
    let result = run(&exe);
    assert_eq!(
        result.status.code(),
        Some(42),
        "exceptions did not unwind correctly through a -r output \
         (stdout {:?}, signal {:?}) — a live exception table was dropped",
        String::from_utf8_lossy(&result.stdout),
        result.status,
    );
}

/// Identical C string literals from different inputs are contributed once
/// under -r, and every reference still reads the right bytes.
#[test]
fn r_coalesces_identical_c_strings() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    // The same long literal in both inputs, plus one of each's own.
    let a = t.cc(
        "lita.c",
        "const char *shared_a(void){ return \"a-shared-literal-of-known-length\"; }\n\
         const char *only_a(void){ return \"only-in-a\"; }\n",
    );
    let b = t.cc(
        "litb.c",
        "const char *shared_b(void){ return \"a-shared-literal-of-known-length\"; }\n\
         const char *only_b(void){ return \"only-in-b\"; }\n",
    );
    let main = t.cc(
        "litmain.c",
        "extern int strcmp(const char*, const char*);\n\
         const char *shared_a(void), *shared_b(void), *only_a(void), *only_b(void);\n\
         int main(void){\n\
           if (strcmp(shared_a(), \"a-shared-literal-of-known-length\")) return 1;\n\
           if (strcmp(shared_b(), \"a-shared-literal-of-known-length\")) return 2;\n\
           if (strcmp(only_a(), \"only-in-a\")) return 3;\n\
           if (strcmp(only_b(), \"only-in-b\")) return 4;\n\
           return 42; }\n",
    );

    let partial = t.link_to_ok("lit.o", &[&a, &b, &main], &["-r"]);

    let merged = cstring_bytes(&partial);
    let total_in = cstring_bytes(&a) + cstring_bytes(&b) + cstring_bytes(&main);
    let shared = "a-shared-literal-of-known-length".len() as u64 + 1;
    assert!(total_in >= shared * 2, "inputs do not both carry the shared literal");
    assert!(
        merged <= total_in - shared,
        "merged __cstring is {merged} bytes against {total_in} across the inputs: \
         the literal both of them contain was contributed twice"
    );

    let exe = t.link_ok(&[&partial], &sdk.libs());
    assert_eq!(
        exit_code(&exe),
        Some(42),
        "a string literal read back through a -r output was wrong \
         (1/2 = the shared one, 3/4 = an input's own)"
    );
}

/// `-r` writes a debug map (N_OSO, N_SO, N_FUN stabs) beside the DWARF it
/// keeps (see `r_preserves_dwarf_for_self_contained_relinking`), which both
/// ld64 and bald carry into the final link and dsymutil follows back to the
/// objects.
#[test]
fn r_emits_a_debug_map_so_the_result_stays_debuggable() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let a = t.cc_with(
        "dm1.c",
        "int dm_helper(int x){ return x*3; }\nint dm1(int x){ return dm_helper(x)+1; }\n",
        &["-g", "-O0"],
    );
    let b = t.cc_with("dm2.c", "extern int dm1(int);\nint main(void){ return dm1(5); }\n", &["-g", "-O0"]);
    let (_, in_secs) = macho_sections(&std::fs::read(&a).unwrap());
    assert!(in_secs.iter().any(|s| s.segment == "__DWARF"), "clang -g produced no __DWARF");

    let partial = t.link_to_ok("dm.o", &[&a, &b], &["-r"]);

    let entries = |exe: &Path| -> usize {
        let o = Command::new("dsymutil").arg("-dump-debug-map").arg(exe).output().unwrap();
        String::from_utf8_lossy(&o.stdout).matches("filename:").count()
    };

    // Through ld64 (via clang), which segfaulted on a malformed map, so the
    // link succeeding is part of the assertion.
    let via_ld64 = t.path("dm_ld64");
    Command::new("clang").input_output(&partial, &via_ld64).checked_as("ld64 could not link the -r output");
    assert_eq!(exit_code(&via_ld64), Some(16));
    // The partial keeps its DWARF, so ld64 maps the partial itself.
    assert!(entries(&via_ld64) >= 1, "ld64 found no debug map in the -r output");

    // Through bald, which has to forward the stabs.
    let via_bald = t.link_ok(&[&partial], &sdk.libs());
    assert_eq!(exit_code(&via_bald), Some(16));
    assert_eq!(entries(&via_bald), 2, "bald's own final link dropped the debug map the -r output carried");

    // The .dSYM built from the map has line info from the original object.
    Command::new("dsymutil").arg(&via_bald).checked_as("dsymutil");
    // dsymutil appends .dSYM to the whole file name.
    let name = via_bald.file_name().unwrap().to_string_lossy().into_owned();
    let dwarf = via_bald.with_file_name(format!("{name}.dSYM")).join("Contents/Resources/DWARF").join(&name);
    let dump = llvm_tool("llvm-dwarfdump").arg("--debug-info").arg(&dwarf).output().unwrap();
    let text = String::from_utf8_lossy(&dump.stdout);
    assert!(
        text.contains("dm_helper") && text.contains("dm1.c"),
        "the .dSYM built from the debug map has no line info for the original source"
    );
}

/// An x86-64 FDE's `pc_begin`, resolved in place by the assembler, becomes
/// an extern SUBTRACTOR/UNSIGNED pair in `-r` output — subtrahend a local
/// symbol at the FDE, minuend the function — as ld64 -r writes it: lld
/// refuses a section-based SUBTRACTOR. Relinked, the FDEs cover the same
/// functions as in a direct link, with lld and with bald.
#[test]
fn r_gives_x86_64_frame_pointers_extern_subtractor_pairs() {
    let Some(t) = Md::with_tools() else { return };
    // `.cfi_escape` (DW_CFA_GNU_args_size) leaves compact unwind out: each
    // function unwinds through its FDE.
    let function = |name: &str, reg: &str, size: u32| {
        format!(
            ".globl {name}\n{name}:\n.cfi_startproc\npushq %{reg}\n.cfi_def_cfa_offset 16\n\
             .cfi_offset %{reg}, -16\n.cfi_escape 0x2e, {size}\npopq %{reg}\nretq\n.cfi_endproc\n"
        )
    };
    let text = ".section __TEXT,__text,regular,pure_instructions\n";
    let a = t.compile(
        &["clang", "-target", "x86_64-apple-macos12"],
        "fa.s",
        &format!("{text}{}{}.subsections_via_symbols\n", function("_main", "rbx", 0x20), function("_g", "r12", 0x30)),
        &[],
    );
    let b = t.compile(
        &["clang", "-target", "x86_64-apple-macos12"],
        "fb.s",
        &format!("{text}{}.subsections_via_symbols\n", function("_f", "rbp", 0x10)),
        &[],
    );
    let partial = t.link_to_ok("f.o", &[&a, &b], &["-r", "-arch", "x86_64"]);
    let relocations = objdump(&["--macho", "-r"], &partial);
    let subtractors: Vec<&str> = relocations.lines().filter(|l| l.contains(" SUB ")).collect();
    assert_eq!(subtractors.len(), 3, "{relocations}");
    assert!(subtractors.iter().all(|l| l.contains("True   SUB")), "{relocations}");
    let fdes = |dylib: &Path| {
        let dump = llvm_tool("llvm-dwarfdump").arg("--eh-frame").arg(dylib).output().unwrap();
        let fdes: Vec<String> =
            String::from_utf8_lossy(&dump.stdout).lines().filter(|l| l.contains("FDE")).map(str::to_owned).collect();
        assert_eq!(fdes.len(), 3, "{}", dylib.display());
        fdes
    };
    let platform = ["-arch", "x86_64", "-platform_version", "macos", "12.0", "12.0", "-dylib"];
    let lld = |name: &str, inputs: &[&Path]| {
        let out = t.path(name);
        Command::new(ld64()).args(platform).args(inputs).arg("-o").arg(&out).checked_as("ld64.lld");
        out
    };
    assert_eq!(fdes(&lld("lr.dylib", &[&partial])), fdes(&lld("ld.dylib", &[&a, &b])));
    let relinked = t.link_to_ok("br.dylib", &[&partial], &platform);
    let direct = t.link_to_ok("bd.dylib", &[&a, &b], &platform);
    assert_eq!(fdes(&relinked), fdes(&direct));
}

/// A losing weak copy kept by `-r` (here, because debug data names its body
/// by section) keeps its own FDE. On arm64 the FDE names its function by the
/// weak symbol, which every other reference resolves to the winner: left that
/// way, the winner got two FDEs, a final link took the loser's, and the kept
/// body had none.
#[test]
fn r_keeps_a_surviving_weak_losers_frame_on_its_own_body() {
    let Some(t) = Md::with_tools() else { return };
    // `.cfi_escape` (DW_CFA_GNU_args_size) makes each function unwind
    // through its FDE.
    let object = |name: &str, size: u32| {
        t.compile(
            &["clang", "-target", "arm64-apple-macos12"],
            &format!("{name}.s"),
            &format!(
                ".section __TEXT,__text,regular,pure_instructions\n.globl _w\n.weak_definition _w\n.p2align 2\n\
                 _w:\nLw:\n.cfi_startproc\nstp x29, x30, [sp, #-16]!\nmov x29, sp\n.cfi_def_cfa w29, 16\n\
                 .cfi_offset w30, -8\n.cfi_offset w29, -16\n.cfi_escape 0x2e, {size}\nldp x29, x30, [sp], #16\nret\n\
                 .cfi_endproc\n.section __DWARF,__debug_junk,regular,debug\n.quad Lw\n.subsections_via_symbols\n"
            ),
            &[],
        )
    };
    let (a, b) = (object("wa", 1), object("wb", 2));
    let partial = t.link_to_ok("w.o", &[&a, &b], &["-r", "-arch", "arm64"]);
    let names: Vec<String> = symbol_table(&std::fs::read(&partial).unwrap()).into_iter().map(|s| s.name).collect();
    assert!(names.iter().any(|n| n.starts_with("l$discarded$weak$")), "the losing body was not kept: {names:?}");
    let relocations = objdump(&["--macho", "-r"], &partial);
    let frames: Vec<&str> = relocations
        .split("Relocation information")
        .filter(|part| part.contains("(__TEXT,__eh_frame)"))
        .flat_map(str::lines)
        .filter(|l| l.contains("UNSIGND"))
        .collect();
    assert_eq!(frames.iter().filter(|l| l.ends_with(" _w")).count(), 1, "{relocations}");
    assert_eq!(frames.iter().filter(|l| l.contains("l$discarded$weak$")).count(), 1, "{relocations}");
}

/// ld64 creates an image 0777 and a `-r` object 0666, less the umask, and a
/// null link of the object must not make it executable.
#[cfg(unix)]
#[test]
fn r_outputs_are_not_executable_even_after_a_null_link() {
    use std::os::unix::fs::PermissionsExt;
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("mode.c", "int mode(int x){ return x + 1; }\n");
    let link = |name: &str, extra: &[&str]| {
        let out = t.path(name);
        let result = Command::new("sh")
            .arg("-c")
            .arg("umask 002 && exec \"$@\"")
            .arg("sh")
            .arg(bald_test_support_base::bald_executable())
            .args(["-platform_version", "macos", "11", "11"])
            .args(["--no-fork", "--stats", "-arch", "arm64", "-o"])
            .arg(&out)
            .args(extra)
            .arg(&object)
            .env("BALD_CACHE", t.path("cache"))
            .checked_as("bald");
        let stats = String::from_utf8_lossy(&result.stderr).into_owned();
        let mode = std::fs::metadata(&out).unwrap().permissions().mode() & 0o777;
        (mode, stats)
    };
    let dylib = ["-dylib", "-undefined", "dynamic_lookup"];
    assert_eq!(link("mode.dylib", &dylib).0, 0o775);
    assert_eq!(link("part.o", &["-r"]).0, 0o664);
    let (mode, stats) = link("part.o", &["-r"]);
    assert!(stats.contains("null-link"), "{stats}");
    assert_eq!(mode, 0o664, "a null link made the -r object executable");
}

/// A `-r` object carries what ld64 -r writes and a final link reads: an
/// LC_DYSYMTAB partitioning locals, defined and undefined externals; a weak
/// definition that stays weak_def_can_be_hidden (so the final image does not
/// export it); no losing weak copies, even ones only DWARF named; and under
/// `-x`, auto-stripped `l` labels for the locals.
#[test]
fn r_keeps_hidden_weak_definitions_and_writes_a_dysymtab() {
    let Some(t) = Md::with_tools() else { return };
    let weak = "inline int __attribute__((noinline)) w(int x){ return x + 1; }\n";
    let a = t.cxx_with(
        "wa.cpp",
        &format!(
            "{weak}static int __attribute__((noinline)) s1(int x){{ volatile int y = x; \
             return w(y) * 2; }}\nint fa(int x){{ return s1(x); }}\n"
        ),
        &["-O1", "-g"],
    );
    let b =
        t.cxx_with("wb.cpp", &format!("{weak}int fa(int);\nint fb(int x){{ return fa(x) + w(x); }}\n"), &["-O1", "-g"]);
    let partial = t.link_to_ok("w.o", &[&a, &b], &["-r", "-arch", "arm64"]);
    let symbols = nm_with(&["-m"], &partial);
    let w: Vec<&str> = symbols.lines().filter(|l| l.ends_with(" __Z1wi")).collect();
    assert!(w.len() == 1 && w[0].contains("(__TEXT,__text) weak external automatically hidden"), "{symbols}");
    assert!(symbols.contains("non-external __ZL2s1i"), "{symbols}");

    let headers = objdump(&["--macho", "--private-headers"], &partial);
    let field = |name: &str| -> u32 {
        let after = headers.split("cmd LC_DYSYMTAB").nth(1).expect(&headers);
        let line = after.lines().find(|l| l.trim().starts_with(name)).unwrap();
        line.split_whitespace().last().unwrap().parse().unwrap()
    };
    let all = nm_with(&["-a", "-p"], &partial).lines().count() as u32;
    let undefined = symbols.lines().filter(|l| l.contains("(undefined)")).count() as u32;
    assert_eq!(field("ilocalsym"), 0);
    assert_eq!(field("iextdefsym"), field("nlocalsym"));
    assert_eq!(field("nextdefsym"), 3, "fa, fb and w:\n{headers}");
    assert_eq!(field("iundefsym"), field("nlocalsym") + 3);
    assert_eq!(field("nundefsym"), undefined);
    assert_eq!(field("nlocalsym") + 3 + undefined, all);

    // The final image keeps w to itself.
    let dylib = t.link_to_ok("w.dylib", &[&partial], &["-arch", "arm64", "-dylib", "-undefined", "dynamic_lookup"]);
    let exported = nm_with(&["-m"], &dylib);
    assert!(exported.contains("non-external (was a private external) __Z1wi"), "{exported}");

    let discarded = t.link_to_ok("x.o", &[&a, &b], &["-r", "-x", "-arch", "arm64"]);
    let symbols = nm_with(&["-m"], &discarded);
    assert!(!symbols.contains("__ZL2s1i"), "{symbols}");
    assert!(symbols.contains("non-external l0"), "{symbols}");
    assert!(symbols.contains("external __Z2fai"), "{symbols}");
}

/// The `-r` output took its CPU subtype from the first input: arm64e code
/// (and its authenticated pointers) merged after an arm64 object came out
/// labelled arm64. As a final link infers it, an arm64e input makes the
/// output arm64e, with that input's capability bits, in either order.
#[test]
fn relocatable_output_is_arm64e_when_an_input_is() {
    let Some(t) = Md::with_tools() else { return };
    let plain = t.cc("plain.c", "long g(long x) { return x * 2; }\n");
    let pac = t.cc("pac.c", "long h(long x) { return x + 1; }\n");
    // An arm64e object, capability bits and all: the subtype is at offset 8.
    let arm64e = 0x8000_0002u32;
    let mut bytes = std::fs::read(&pac).unwrap();
    bytes[8..12].copy_from_slice(&arm64e.to_le_bytes());
    std::fs::write(&pac, bytes).unwrap();
    for (name, inputs) in [("first.o", [&*plain, &*pac]), ("second.o", [&*pac, &*plain])] {
        let merged = t.link_to_ok(name, &inputs, &["-r"]);
        let header = std::fs::read(&merged).unwrap();
        assert_eq!(Le::get_at::<u32>(&header, 8), arm64e, "{name}");
    }
}

/// An FDE in `__debug_frame` names its CIE by a plain offset, which `-r` has
/// to move with the object's part of the section.
#[test]
fn r_keeps_each_debug_frame_entry_on_its_own_cie() {
    let Some(t) = Md::with_tools() else { return };
    for target in ["arm64-apple-macos12", "x86_64-apple-macos12"] {
        let object = |name: &str| {
            let function = |f: &str| format!(".globl _{name}{f}\n_{name}{f}:\n.cfi_startproc\nret\n.cfi_endproc\n");
            t.compile(
                &["clang", "-target", target],
                &format!("{name}.s"),
                &format!(".cfi_sections .debug_frame\n.text\n{}{}", function("f"), function("g")),
                &[],
            )
        };
        let objects = [object("dfa"), object("dfb"), object("dfc")];
        let arch = target.split('-').next().unwrap();
        let inputs: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
        let platform = ["-r", "-arch", arch, "-platform_version", "macos", "12.0", "12.0"];
        let out = t.link_to_ok("df.o", &inputs, &platform);
        let dump = llvm_tool("llvm-dwarfdump").arg("--debug-frame").arg(&out).output().unwrap();
        let text = String::from_utf8_lossy(&dump.stdout);
        let (mut cies, mut fdes) = (Vec::new(), 0);
        for line in text.lines() {
            if line.ends_with(" CIE") {
                cies.push(line.split(' ').next().unwrap().to_owned());
            } else if let Some((_, rest)) = line.split_once(" FDE cie=") {
                fdes += 1;
                assert_eq!(rest.split(' ').next(), cies.last().map(String::as_str), "{target}:\n{text}");
            }
        }
        assert_eq!((cies.len(), fdes), (3, 6), "{target}:\n{text}");
    }
}

/// Zig's own backend leaves the debug sections it reserves zeroed. A `-r` of
/// one object moves none of its debug offsets, so it needs none of them.
#[test]
fn r_of_one_object_does_not_need_readable_dwarf() {
    let Some(t) = Md::with_tools() else { return };
    let source = ".text\n.globl _f\n_f:\nret\n.section __DWARF,__debug_info,regular,debug\n.zero 64\n";
    let input = t.compile(&["clang", "-target", "arm64-apple-macos12"], "zeroed.s", source, &[]);
    let platform = ["-r", "-arch", "arm64", "-platform_version", "macos", "12.0", "12.0"];
    let out = t.link_to_ok("zeroed-r.o", &[&input], &platform);
    assert_eq!(section(&std::fs::read(&out).unwrap(), "__debug_info").unwrap().size, 64);
}

/// `-r` names each x86_64 FDE by a label. Merged again with an object whose
/// copy of an inline function wins, the losing copy's FDE goes, and the labels
/// after it must follow their FDEs.
#[test]
fn r_merges_its_own_output_after_pruning_frames() {
    let Some(t) = Md::with_tools() else { return };
    let function = |name: &str, weak: bool, size: u32| {
        format!(
            ".globl {name}\n{}{name}:\n.cfi_startproc\npushq %rbx\n.cfi_def_cfa_offset 16\n\
             .cfi_offset %rbx, -16\n.cfi_escape 0x2e, {size}\npopq %rbx\nretq\n.cfi_endproc\n",
            if weak { format!(".weak_definition {name}\n") } else { String::new() }
        )
    };
    let object = |name: &str, functions: &[String]| {
        t.compile(
            &["clang", "-target", "x86_64-apple-macos12"],
            name,
            &format!(
                ".section __TEXT,__text,regular,pure_instructions\n{}.subsections_via_symbols\n",
                functions.concat()
            ),
            &[],
        )
    };
    let a = object("na.s", &[function("_w", true, 0x10), function("_a", false, 0x20)]);
    let b = object("nb.s", &[function("_w", true, 0x30), function("_b", false, 0x40), function("_c", false, 0x50)]);
    let relocatable = ["-r", "-arch", "x86_64"];
    let inner = t.link_to_ok("inner.o", &[&b], &relocatable);
    let nested = t.link_to_ok("nested.o", &[&a, &inner], &relocatable);
    let platform = ["-arch", "x86_64", "-platform_version", "macos", "12.0", "12.0", "-dylib"];
    let frames = |image: &Path| {
        let dump = llvm_tool("llvm-dwarfdump").arg("--eh-frame").arg(image).output().unwrap();
        String::from_utf8_lossy(&dump.stdout)
            .lines()
            .filter(|l| l.contains("FDE") || l.contains("args_size"))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let direct = frames(&t.link_to_ok("nd.dylib", &[&a, &b], &platform));
    assert_eq!(direct.iter().filter(|l| l.contains("FDE")).count(), 4, "{direct:?}");
    assert_eq!(frames(&t.link_to_ok("nr.dylib", &[&nested], &platform)), direct);
}

/// Merged image info leaves the labels of the other inputs' records inside
/// the section, however often the result is merged again.
#[test]
fn r_keeps_image_info_labels_inside_the_merged_record() {
    let Some(t) = Md::with_tools() else { return };
    let object = |name: &str| {
        t.compile(
            &["clang", "-target", "arm64-apple-macos12"],
            &format!("{name}.s"),
            &format!(
                ".section __DATA,__objc_imageinfo,regular,no_dead_strip\n{name}_info:\n.long 0\n.long 64\n\
                 .data\n.globl _{name}\n_{name}:\n.quad 1\n.subsections_via_symbols\n"
            ),
            &[],
        )
    };
    let relocatable = ["-r", "-arch", "arm64"];
    let mut merged = object("i0");
    for round in 1..4 {
        let next = object(&format!("i{round}"));
        merged = t.link_to_ok(&format!("m{round}.o"), &[&next, &merged], &relocatable);
        let image = std::fs::read(&merged).unwrap();
        let info = section(&image, "__objc_imageinfo").unwrap();
        assert_eq!(info.size, 8);
        for symbol in symbol_table(&image).iter().filter(|s| s.name.ends_with("_info")) {
            assert!((info.address..=info.address + 8).contains(&symbol.n_value), "{} is outside", symbol.name);
        }
    }
    t.link_to_ok("info.dylib", &[&merged], &["-arch", "arm64", "-platform_version", "macos", "12.0", "12.0", "-dylib"]);
}
