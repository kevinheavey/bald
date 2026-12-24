use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::image::{
    LC_LOAD_DYLIB, LC_RPATH, dylib_commands, load_commands, read_at_vmaddr, segments,
};
use bald_test_support_macho::macho::{
    ARM64, Md, Sdk, can_execute_macho, exit_code, have_clangxx, have_tools, ld64, nm, nm_with, objdump, run, sym_addr,
};
use std::collections::{HashMap, HashSet};
use std::{path::Path, process::Command};

const FOLDABLE_BODY: &str = "(int x){ int a = x*7+3; for(int i=0;i<4;i++) a = a*31 ^ (a>>3); return a; }";

#[test]
fn folded_functions_and_strings_keep_the_strictest_live_alignment() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        let body = if arch == "arm64" { "mov w0,#42\nret" } else { "mov $42,%eax\nret" };
        let low = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            "low.s",
            &format!(
                ".text\n.globl _pad,_low\n.private_extern _low\n_pad:\nnop\n_low:\n{body}\n\
                 .section __TEXT,__cstring,cstring_literals\n.globl _prefix,_lowstr\n\
                 _prefix:\n.asciz \"x\"\n_lowstr:\n.asciz \"hello\"\n.subsections_via_symbols\n"
            ),
            &[],
        );
        let high = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            "high.s",
            &format!(
                ".text\n.p2align 6\n.globl _high\n.private_extern _high\n_high:\n{body}\n\
                 .section __TEXT,__cstring,cstring_literals\n.p2align 6\n.globl _highstr\n\
                 _highstr:\n.asciz \"hello\"\n.subsections_via_symbols\n"
            ),
            &[],
        );
        let weak = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            "discarded.s",
            &format!(
                ".text\n.globl _discarded\n.weak_definition _discarded\n_discarded:\n{body}\n.subsections_via_symbols\n"
            ),
            &[],
        );
        let replacement = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            "replacement.s",
            ".text\n.globl _discarded\n_discarded:\nret\n.subsections_via_symbols\n",
            &[],
        );
        for mode in ["--icf=none", "--icf=all", "-O1"] {
            for dead_strip in [false, true] {
                for (reverse, coalesced) in [(false, false), (true, false), (false, true)] {
                    let mut inputs =
                        if reverse { vec![high.as_path(), low.as_path()] } else { vec![low.as_path(), high.as_path()] };
                    if coalesced {
                        // ICF's first representative is an overridden weak
                        // copy. Its live stand-in must inherit the alignment.
                        inputs.insert(0, weak.as_path());
                        inputs.push(replacement.as_path());
                    }
                    let mut flags = vec!["-dylib", "--deduplicate-strings", mode, "-u", "_low", "-u", "_high"];
                    if dead_strip {
                        flags.push("-dead_strip");
                    }
                    let image = t.link_ok(&inputs, &flags);
                    let high = sym_addr(&image, "_high");
                    let string = sym_addr(&image, "_highstr");
                    assert_eq!(high % 64, 0, "{arch}/{mode}/{dead_strip}: code alignment lost");
                    assert_eq!(string % 64, 0, "{arch}/{mode}/{dead_strip}: string alignment lost");
                    if mode != "--icf=none" {
                        assert_eq!(high, sym_addr(&image, "_low"), "functions did not fold");
                    }
                    assert_eq!(string, sym_addr(&image, "_lowstr"), "strings did not fold");
                    let bytes = std::fs::read(&image).unwrap();
                    assert_eq!(read_at_vmaddr(&bytes, string, 6).unwrap(), b"hello\0");
                }
            }
        }
    }
}

/// Functions that fold keep the alignment of each, also when their sections
/// are equally aligned and only the offsets there tell which needs more, or
/// when the more aligned section holds the less aligned function.
#[test]
fn folded_functions_of_equally_aligned_sections_keep_the_strictest_alignment() {
    skip_unless!(have_tools());
    let t = Md::new();
    for arch in ["arm64", "x86_64"] {
        let (ret, body) = if arch == "arm64" { ("ret", "mov w0,#42\nret") } else { ("nop;nop;nop;ret", "nop;hlt;ret") };
        // Each function's name, the alignment of its section and its own.
        let object = |name: &str, section: u32, own: u32| {
            t.compile(
                &["clang", "-target", &format!("{arch}-apple-macos11")],
                &format!("{arch}_{name}_{section}_{own}.s"),
                &format!(
                    ".text\n.p2align {section}\n.globl _start_{name}\n.private_extern _{name}\n_start_{name}: {ret}\n\
                     .p2align {own}\n_{name}:\n{body}\n.subsections_via_symbols\n"
                ),
                &[],
            )
        };
        for (low, high) in [((5, 2), (5, 5)), ((5, 3), (5, 4)), ((5, 2), (4, 4)), ((3, 3), (5, 2))] {
            let objects = [object("low", low.0, low.1), object("high", high.0, high.1)];
            for reverse in [false, true] {
                let mut inputs = [objects[0].as_path(), &objects[1]];
                if reverse {
                    inputs.reverse();
                }
                for mode in ["--icf=all", "-O1"] {
                    let image = t.link_ok(&inputs, &["-dylib", mode, "-u", "_low", "-u", "_high"]);
                    let address = sym_addr(&image, "_high");
                    let what = format!("{arch} {low:?} {high:?} {mode} reverse={reverse}");
                    assert_eq!(address, sym_addr(&image, "_low"), "{what}: functions did not fold");
                    assert_eq!(address % (1 << low.1.max(high.1)), 0, "{what}: alignment lost at {address:#x}");
                }
            }
        }
    }
}

/// Read the address an ARM64 ADRP/ADD pair actually computes.
fn icf_address(image: &Path, symbol: &str) -> u64 {
    let address = sym_addr(image, symbol);
    let image = std::fs::read(image).unwrap();
    let code = read_at_vmaddr(&image, address, 8).unwrap();
    let page = bald_aarch64_encoding::adr_immediate(Le::get_at::<u32>(&code, 0));
    (address & !0xfff).wrapping_add_signed(page << 12) + u64::from((Le::get_at::<u32>(&code, 4) >> 10) & 0xfff)
}

#[test]
fn icf_relocation_targets_follow_overridden_weak_definitions() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        let (body, strong, branch) = if arch == "arm64" {
            ("mov w0,#11\nret", "mov w0,#42\nret", "b")
        } else {
            ("mov $11,%eax\nret", "mov $42,%eax\nret", "jmp")
        };
        let object = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            "weak.s",
            &format!(
                ".text\n.globl _weak\n.weak_definition _weak\n_weak:\n{body}\n\
                 .globl _local\n.private_extern _local\n_local:\n{body}\n\
                 .globl _caller_weak, _caller_local, _clone\n\
                 .private_extern _caller_weak, _caller_local, _clone\n\
                 _caller_weak:\n{branch} _weak\n_caller_local:\n{branch} _local\n\
                 _clone:\n{branch} _weak\n.subsections_via_symbols\n"
            ),
            &[],
        );
        let override_object = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            "strong.s",
            &format!(".text\n.globl _weak\n_weak:\n{strong}\n.subsections_via_symbols\n"),
            &[],
        );
        for threads in ["--threads=1", "--threads=4"] {
            let image = t.link_ok(&[&object, &override_object], &["-dylib", "--icf=all", threads]);
            let weak = sym_addr(&image, "_caller_weak");
            let local = sym_addr(&image, "_caller_local");
            assert_ne!(weak, local, "{arch}: callers of different final definitions folded");
            assert_eq!(weak, sym_addr(&image, "_clone"));
            let bytes = std::fs::read(&image).unwrap();
            for (caller, target) in [(weak, "_weak"), (local, "_local")] {
                let code = read_at_vmaddr(&bytes, caller, if arch == "arm64" { 4 } else { 5 }).unwrap();
                let actual = if arch == "arm64" {
                    let delta = i64::from((Le::get_at::<u32>(&code, 0) << 6) as i32 >> 6) << 2;
                    caller.wrapping_add_signed(delta)
                } else {
                    assert_eq!(code[0], 0xe9);
                    (caller + 5).wrapping_add_signed(i64::from(Le::get_at::<u32>(&code, 1) as i32))
                };
                assert_eq!(actual, sym_addr(&image, target), "{arch}: wrong branch target");
            }
        }
    }
}

#[test]
fn icf_relocation_addends_are_constants_rather_than_atom_ids() {
    let Some(t) = Md::with_tools() else { return };
    // Addends 1 and 2 happen to name the two identical leading code atoms
    // when misread as section ordinals. They must remain distinct values.
    let mut source = String::from(".text\n.globl _p,_q\n_p:\nmov w0,#11\nret\n_q:\nmov w0,#11\nret\n");
    for (name, addend) in [("a", 1), ("b", 2), ("c", 1), ("d", 4097)] {
        source.push_str(&format!(
            ".globl _{name}\n_{name}:\nadrp x0,_data+({addend})@PAGE\n\
             add x0,x0,_data+({addend})@PAGEOFF\nret\n"
        ));
    }
    source.push_str(".data\n.globl _data\n_data:\n.space 8\n.subsections_via_symbols\n");
    let object = t.compile(&["clang", "-target", ARM64], "addends.s", &source, &[]);
    for threads in ["--threads=1", "--threads=4"] {
        let image = t.link_ok(&[&object], &["-dylib", "--icf=all", threads]);
        assert_eq!(sym_addr(&image, "_p"), sym_addr(&image, "_q"));
        assert_eq!(sym_addr(&image, "_a"), sym_addr(&image, "_c"));
        let data = sym_addr(&image, "_data");
        for (name, addend) in [("_a", 1), ("_b", 2), ("_c", 1), ("_d", 4097)] {
            assert_eq!(icf_address(&image, name), data.wrapping_add_signed(addend), "{name}");
        }
    }
}

#[test]
fn icf_relocation_absolute_symbols_compare_by_value() {
    let Some(t) = Md::with_tools() else { return };
    let objects: Vec<_> = [("a", 11), ("b", 42), ("c", 11)]
        .into_iter()
        .map(|(name, value)| {
            t.compile(
                &["clang", "-target", ARM64],
                &format!("{name}.s"),
                &format!(
                    ".text\n.globl _{name}\n_{name}:\nadrp x0,lvalue@PAGE\n\
                     add x0,x0,lvalue@PAGEOFF\nret\n.set lvalue,{value}\n.subsections_via_symbols\n"
                ),
                &[],
            )
        })
        .collect();
    for threads in ["--threads=1", "--threads=4"] {
        let image = t.link_ok(
            &objects.iter().map(|object| object.as_path()).collect::<Vec<_>>(),
            &["-dylib", "--icf=all", threads],
        );
        assert_eq!(sym_addr(&image, "_a"), sym_addr(&image, "_c"));
        for (name, value) in [("_a", 11), ("_b", 42), ("_c", 11)] {
            assert_eq!(icf_address(&image, name), value, "{name}");
        }
    }
}

#[test]
fn icf_relocation_targets_keep_flat_namespace_bindings_distinct() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        let (body, branch) = if arch == "arm64" { ("mov w0,#11\nret", "b") } else { ("mov $11,%eax\nret", "jmp") };
        let object = t.compile(
            &["clang", "-target", &format!("{arch}-apple-macos11")],
            "flat.s",
            &format!(
                ".text\n.globl _p,_q,_a,_b,_clone\n\
                 .private_extern _a,_b,_clone\n_p:\n{body}\n_q:\n{body}\n\
                 _a:\n{branch} _p\n_b:\n{branch} _q\n_clone:\n{branch} _p\n\
                 .subsections_via_symbols\n"
            ),
            &[],
        );
        for mode in ["--icf=all", "-O1"] {
            let image = t.link_ok(
                &[&object],
                &["-dylib", "-flat_namespace", mode, "-dead_strip", "-u", "_a", "-u", "_b", "-u", "_clone"],
            );
            let a = sym_addr(&image, "_a");
            let b = sym_addr(&image, "_b");
            assert_ne!(a, b, "{arch}/{mode}: different dyld bindings folded");
            assert_eq!(a, sym_addr(&image, "_clone"));
            let bytes = std::fs::read(&image).unwrap();
            let destination = |address| {
                let code = read_at_vmaddr(&bytes, address, if arch == "arm64" { 4 } else { 5 }).unwrap();
                if arch == "arm64" {
                    address.wrapping_add_signed(i64::from((Le::get_at::<u32>(&code, 0) << 6) as i32 >> 6) << 2)
                } else {
                    assert_eq!(code[0], 0xe9);
                    (address + 5).wrapping_add_signed(i64::from(Le::get_at::<u32>(&code, 1) as i32))
                }
            };
            assert_ne!(destination(a), destination(b), "{arch}/{mode}: same dyld stub");
        }
    }
}

/// The instructions of two catch clauses can match while their type tables
/// differ. Only handlers whose code and exception metadata match may fold.
#[test]
fn icf_distinguishes_exception_types_and_folds_matching_handlers() {
    skip_unless!(have_tools() && have_clangxx());
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        let mut objects: Vec<_> = [("a", "A"), ("b", "B"), ("c", "A"), ("d", "A"), ("e", "A")]
            .into_iter()
            .map(|(name, tag)| {
                let declaration = if matches!(name, "d" | "e") {
                    format!("namespace {{ struct {tag} {{ int value; }}; }}")
                } else {
                    format!("struct {tag} {{ int value; }};")
                };
                t.compile(
                    &["clang++", "-target", &format!("{arch}-apple-macos11")],
                    &format!("{name}.cpp"),
                    &format!(
                        "{declaration} void may_throw(int);\n\
                         __attribute__((visibility(\"hidden\"))) int {name}(int x) {{\n\
                         try {{ may_throw(x); }} catch(const {tag} &v) {{return v.value;}} return 0; }}\n"
                    ),
                    &["-O2"],
                )
            })
            .collect();
        // Two catch types exercise the general borrowed-table path too.
        for (name, first, second) in [("fa", "A", "B"), ("fb", "B", "A"), ("fc", "A", "B")] {
            objects.push(t.compile(&["clang++", "-target", &format!("{arch}-apple-macos11")],
                &format!("{name}.cpp"), &format!(
                    "struct A {{ int value; }}; struct B {{ int value; }}; void may_throw(int);\n\
                     __attribute__((visibility(\"hidden\"))) int {name}(int x) {{ try{{may_throw(x);}}\n\
                     catch(const {first} &v){{return v.value;}} catch(const {second} &v){{return v.value+1;}} return 0; }}\n"), &["-O2"]));
        }
        let refs: Vec<_> = objects.iter().map(|object| object.as_path()).collect();
        for mode in ["--icf=all", "-O1"] {
            let image = t.link_to_ok(&format!("{mode}.dylib"), &refs, &icf_library_flags(arch, mode));
            let a = sym_addr(&image, "__Z1ai");
            assert_ne!(a, sym_addr(&image, "__Z1bi"), "{arch}/{mode}: distinct catch types folded");
            assert_eq!(a, sym_addr(&image, "__Z1ci"), "{arch}/{mode}: identical handlers did not fold");
            // Anonymous-namespace types have the same symbol spelling in
            // separate objects, but distinct identities at runtime.
            let d = sym_addr(&image, "__Z1di");
            assert_ne!(d, sym_addr(&image, "__Z1ei"), "local type identities folded");
            assert_ne!(a, d, "external and local type identities folded");
            let fa = sym_addr(&image, "__Z2fai");
            assert_eq!(fa, sym_addr(&image, "__Z2fci"), "matching multi-type handlers did not fold");
            assert_ne!(fa, sym_addr(&image, "__Z2fbi"), "different multi-type handlers folded");
        }
        // Narrow deduplication keeps the LSDA section whole: compare each
        // function's record rather than including its siblings or position.
        let combined = t.compile(
            &["clang++", "-target", &format!("{arch}-apple-macos11")],
            "combined.cpp",
            "struct A { int value; }; struct B { int value; }; void may_throw(int);\n\
             __attribute__((visibility(\"hidden\"))) int a(int x) {try{may_throw(x);}catch(const A &v){return v.value;}return 0;}\n\
             __attribute__((visibility(\"hidden\"))) int b(int x) {try{may_throw(x);}catch(const B &v){return v.value;}return 0;}\n\
             __attribute__((visibility(\"hidden\"))) int c(int x) {try{may_throw(x);}catch(const A &v){return v.value;}return 0;}\n\
             __attribute__((visibility(\"hidden\"))) int wa(int x) { return a(x); }\n\
             __attribute__((visibility(\"hidden\"))) int wb(int x) { return b(x); }\n\
             __attribute__((visibility(\"hidden\"))) int wc(int x) { return c(x); }\n\
             int tail(int x) { return x + 7; }\n",
            &["-O2", "-fno-inline"],
        );
        for mode in ["--icf=all", "-O1"] {
            let image = t.link_to_ok(&format!("combined-{mode}.dylib"), &[&combined], &icf_library_flags(arch, mode));
            let a = sym_addr(&image, "__Z1ai");
            assert_ne!(a, sym_addr(&image, "__Z1bi"), "{arch}/{mode}: combined catch types folded");
            assert_eq!(a, sym_addr(&image, "__Z1ci"), "{arch}/{mode}: combined matching handlers did not fold");
            let wa = sym_addr(&image, "__Z2wai");
            assert_eq!(wa, sym_addr(&image, "__Z2wci"), "matching wrapper targets did not fold");
            assert_ne!(wa, sym_addr(&image, "__Z2wbi"), "metadata split did not reach wrapper callers");
        }
        if arch == "arm64" && can_execute_macho() {
            let Some(sdk) = Sdk::find() else { continue };
            let main = t.cxx_with(
                "main.cpp",
                "struct A { int value; }; struct B { int value; };\n\
                 int a(int); int b(int); int c(int);\n\
                 void may_throw(int x) { if (x == 1) throw A{42}; throw B{43}; }\n\
                 int check(int (*f)(int), int x) { try { return f(x); } catch (...) { return -1; } }\n\
                 int main() { return check(a,1)==42 && check(b,1)==-1 && check(c,1)==42\n\
                   && check(a,2)==-1 && check(b,2)==43 && check(c,2)==-1 ? 42 : 1; }\n",
                &["-O2"],
            );
            let inputs = [&refs[..], &[main.as_path()]].concat();
            let image = t.link_to_ok("handlers", &inputs, &sdk.with(&["--icf=all", "-lc++"]));
            assert_eq!(exit_code(&image), Some(42), "wrong catch clause after folding");
        }
    }
}

/// A frame's personality and encoding matter even when it has no LSDA.
#[test]
fn icf_distinguishes_personalities_and_unwind_encodings() {
    use bald_test_support_macho::macho::sym_addr;
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        let mut assembly = String::from(".section __TEXT,__text,regular,pure_instructions\n.subsections_via_symbols\n");
        for name in ["a", "b", "c", "d"] {
            assembly.push_str(&format!(".globl _{name}\n.private_extern _{name}\n_{name}:\nret\n"));
        }
        assembly.push_str(".section __LD,__compact_unwind,regular,debug\n.p2align 3\n");
        for (name, personality, encoding) in [
            ("a", "pa", 0x02000000),
            ("b", "pb", 0x02000000),
            ("c", "pa", 0x02000000),
            ("d", "pa", if arch == "arm64" { 0x04000000 } else { 0x01000000 }),
        ] {
            assembly.push_str(&format!(
                ".quad _{name}\n.long {}\n.long {encoding}\n.quad _{personality}\n.quad 0\n",
                if arch == "arm64" { 4 } else { 1 }
            ));
        }
        let object = t.compile(&["clang", "-target", &format!("{arch}-apple-macos11")], "frames.s", &assembly, &[]);
        for mode in ["--icf=all", "-O1"] {
            let image = t.link_to_ok(&format!("{mode}.dylib"), &[&object], &icf_library_flags(arch, mode));
            let a = sym_addr(&image, "_a");
            assert_eq!(a, sym_addr(&image, "_c"), "{arch}/{mode}: matching frames did not fold");
            assert_ne!(a, sym_addr(&image, "_b"), "{arch}/{mode}: different personalities folded");
            assert_ne!(a, sym_addr(&image, "_d"), "{arch}/{mode}: different encodings folded");
        }
    }
}

/// --icf=all folds two identical functions onto one address, and the program
/// still works. clang puts a whole TU in one `__text`, so this checks the
/// addresses, not just a smaller output.
#[test]
fn icf_folds_identical_functions_to_one_address() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let a = t.cc("ia.c", &format!("int alpha{FOLDABLE_BODY}"));
    let b = t.cc("ib.c", &format!("int beta{FOLDABLE_BODY}"));
    let m = t.cc(
        "im.c",
        "int alpha(int); int beta(int);\n\
         int main(void){ return alpha(5) == beta(5) ? 42 : 1; }",
    );

    let mut addrs = Vec::new();
    for (label, extra) in [("plain", vec![]), ("icf", vec!["--icf=all"])] {
        let exe = t.link_to_ok(&format!("{label}.out"), &[&a, &b, &m], &sdk.with(&extra));
        assert_eq!(exit_code(&exe), Some(42), "{label}: wrong result");
        let syms = nm(&exe);
        let at = |want: &str| -> String {
            syms.lines()
                .find(|l| l.trim_end().ends_with(want))
                .unwrap_or_else(|| panic!("{label}: no {want}:\n{syms}"))
                .split_whitespace()
                .next()
                .unwrap()
                .to_string()
        };
        addrs.push((at(" _alpha"), at(" _beta")));
    }
    let (pa, pb) = &addrs[0];
    let (ia, ib) = &addrs[1];
    assert_ne!(pa, pb, "without --icf the two functions must stay separate");
    assert_eq!(ia, ib, "--icf=all did not fold two identical functions");
}

/// Folding must not break unwinding: `__compact_unwind` names its function
/// and LSDA with section-based relocations, which atom splitting renumbers.
#[test]
fn icf_preserves_exception_handling() {
    let Some((t, sdk)) = Md::with_native_cxx_sdk() else { return };
    // -isysroot: an explicit -target finds no SDK headers on its own.
    let cpp = |name: &str, src: &str| t.cxx_with(name, src, &["-isysroot", &sdk.path, "-O1"]);
    // A foldable pair alongside throwing code.
    let ea = cpp(
        "ea.cpp",
        "#include <stdexcept>\n\
         int alpha(int x){ int a=x*7+3; for(int i=0;i<4;i++) a=a*31^(a>>3); return a; }\n\
         void thrower_a(int x){ if (x>2) throw std::runtime_error(\"boom-a\"); }\n",
    );
    let eb = cpp(
        "eb.cpp",
        "#include <stdexcept>\n\
         int beta(int x){ int a=x*7+3; for(int i=0;i<4;i++) a=a*31^(a>>3); return a; }\n\
         void thrower_b(int x){ if (x>2) throw std::runtime_error(\"boom-b\"); }\n",
    );
    let em = cpp(
        "em.cpp",
        "#include <stdexcept>\n\
         int alpha(int); int beta(int); void thrower_a(int); void thrower_b(int);\n\
         int main(){\n\
           if (alpha(5) != beta(5)) return 1;\n\
           int c = 0;\n\
           try { thrower_a(9); } catch (const std::exception&) { c++; }\n\
           try { thrower_b(9); } catch (const std::exception&) { c++; }\n\
           return c == 2 ? 42 : 2;\n\
         }\n",
    );
    let exe = t.link_to_ok("icfeh.out", &[&ea, &eb, &em], &sdk.with(&["--icf=all", "-lc++"]));
    assert_eq!(exit_code(&exe), Some(42), "exceptions broke under --icf (134 = aborted, i.e. nothing caught)");
}

/// `--icf=safe` folds what clang's `-faddrsig` tables leave out, as
/// ld64.lld does: exported, hidden and local functions alike, but not one
/// whose address some object takes, whether its own object (`_ta`) or
/// another (`_xa`, named in the other object's table as an undefined). The
/// table itself is not output. An object without a table folds nothing:
/// clang emits none for Apple targets by default, and any address such an
/// object takes may be compared.
#[test]
fn icf_safe_folds_what_no_addrsig_table_observes() {
    let Some(t) = Md::with_tools() else { return };
    let body = |name: &str, k: u32| format!("{name}(int x){{ return x*{k}+3; }}\n");
    let mut src = String::new();
    for (pair, k, prefix) in [
        ("g", 7, ""),
        ("h", 9, "__attribute__((visibility(\"hidden\"))) "),
        ("s", 11, "static "),
        ("t", 13, "__attribute__((visibility(\"hidden\"))) "),
        ("x", 15, ""),
    ] {
        for side in ["a", "b"] {
            src.push_str(&format!("{prefix}int {}", body(&format!("{pair}{side}"), k)));
        }
    }
    src.push_str(
        "int (*volatile pt)(int) = ta;\nint (*volatile pt2)(int) = tb;\n\
         int use(int x){ return sa(x)+sb(x); }\n",
    );
    let flags = ["-O1", "-fno-inline", "-faddrsig"];
    let with = t.cc_with("safe.c", &src, &flags);
    let taker = t.cc_with("taker.c", "int xa(int);\nint (*volatile px)(int) = xa;\n", &flags);
    let without = t.cc_with("plain.c", &src, &["-O1", "-fno-inline"]);
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "-dylib"];
    let link = |name: &str, objs: &[&Path], safe: bool| {
        let mut flags = base.to_vec();
        if safe {
            flags.push("--icf=safe");
        }
        t.link_to_ok(name, objs, &flags)
    };
    let folded =
        |image: &Path, pair: &str| sym_addr(image, &format!("_{pair}a")) == sym_addr(image, &format!("_{pair}b"));
    let safe = link("safe.dylib", &[&with, &taker], true);
    let expected = [("g", true), ("h", true), ("s", true), ("t", false), ("x", false)];
    for (pair, fold) in expected {
        assert_eq!(folded(&safe, pair), fold, "--icf=safe, _{pair}a/_{pair}b");
    }
    assert!(!objdump(&["-h"], &safe).contains("__llvm_addrsig"), "the address-significance table must not be output");
    let plain = link("plain.dylib", &[&with, &taker], false);
    for (pair, _) in expected {
        assert!(!folded(&plain, pair), "no folding without --icf: _{pair}");
    }
    // ld64.lld folds the same pairs.
    let reference = t.path("reference.dylib");
    Command::new(ld64()).args(base).args(["--icf=safe", "-o"]).arg(&reference).args([&with, &taker]).checked_output();
    for (pair, fold) in expected {
        assert_eq!(folded(&reference, pair), fold, "ld64.lld --icf=safe, _{pair}");
    }
    // Without a table any address may be compared, `_ta` and `_tb`'s are:
    // nothing folds, as ld64.lld leaves it.
    let untabled = link("untabled.dylib", &[&without], true);
    let reference = t.path("untabled-reference.dylib");
    Command::new(ld64()).args(base).args(["--icf=safe", "-o"]).arg(&reference).arg(&without).checked_output();
    for (pair, _) in expected {
        assert!(!folded(&untabled, pair), "no table, _{pair}");
        assert!(!folded(&reference, pair), "ld64.lld, no table, _{pair}");
    }
}

/// Deduplication folds weak definitions only when no image can see them,
/// but read that from each copy alone: where a hidden copy won coalescing,
/// two exported weak functions whose addresses another object returns
/// were folded onto one address. A weak name is exported if any copy is.
#[test]
fn deduplication_keeps_weak_functions_any_copy_exports() {
    let Some(t) = Md::with_tools() else { return };
    let hidden = t.cc_with(
        "hidden.c",
        "__attribute__((weak, noinline, visibility(\"hidden\"))) long w1(long x) { return x * 8 + 1; }\n\
         __attribute__((weak, noinline, visibility(\"hidden\"))) long w2(long x) { return x * 8 + 1; }\n\
         long use(void) { return w1(1) + w2(2); }\n",
        &["-O2"],
    );
    let exported = t.cc_with(
        "exported.c",
        "typedef long (*fp)(long);\n__attribute__((weak, noinline)) long w1(long x) { return x * 8 + 1; }\n\
         __attribute__((weak, noinline)) long w2(long x) { return x * 8 + 1; }\n\
         fp pa(void) { return &w1; }\nfp pb(void) { return &w2; }\n",
        &["-O2"],
    );
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "-dylib", "-O1"];
    let dylib = t.link_to_ok("dedup.dylib", &[&hidden, &exported], &base);
    assert_ne!(sym_addr(&dylib, "_w1"), sym_addr(&dylib, "_w2"), "exported weak functions were folded");
}

/// `-r` merging an object without an address-significance table with one
/// that has one kept the table: it then spoke for both, leaving the first
/// object's symbols unlisted, and `--icf=safe` folded two of its functions
/// although any address such an object takes may be compared. A merged
/// table is kept only when every input has one.
#[test]
fn relocatable_links_keep_addrsig_tables_only_from_all_inputs() {
    let Some(t) = Md::with_tools() else { return };
    // No address of `fa` or `fb` is taken: only a missing table protects them.
    let compared = "int fa(int x){ return x*13+7; }\nint fb(int x){ return x*13+7; }\n";
    let other = "int g(int x){ return x+1; }\nint (*volatile pg)(int) = g;\n";
    let flags = ["-O1", "-fno-inline"];
    let untabled = t.cc_with("compared.c", compared, &flags);
    let tabled = t.cc_with("other.c", other, &["-O1", "-fno-inline", "-faddrsig"]);
    let tabled_too = t.cc_with("compared2.c", compared, &["-O1", "-fno-inline", "-faddrsig"]);
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"];
    let folded = |image: &Path| sym_addr(image, "_fa") == sym_addr(image, "_fb");
    for (name, inputs, fold) in [("mixed", [&untabled, &tabled], false), ("tabled", [&tabled_too, &tabled], true)] {
        let merged =
            t.link_to_ok(&format!("{name}.o"), &inputs.map(|path| path.as_path()), &[&["-r"], &base[..]].concat());
        let dylib =
            t.link_to_ok(&format!("{name}.dylib"), &[&merged], &[&base[..], &["-dylib", "--icf=safe"]].concat());
        assert_eq!(folded(&dylib), fold, "{name}");
    }
}

/// Every symbol ld64 defines, bald defines too — including the synthesized
/// `__mh_execute_header`, local functions and local data.
#[test]
fn macho_symbol_table_is_not_thinner_than_ld64s() {
    skip_unless!(have_tools(), "skipping: arm64 cross toolchain unavailable");
    let sdk = Sdk::or_stand_in();
    let t = Md::new();
    let o = t.cc(
        "syms.c",
        "static const int tbl0[4] = {1,2,3,4};\n\
         static int helper(int x){ return x*3 + tbl0[x & 3]; }\n\
         int exported_fn(int x){ return helper(x) + 7; }\n\
         int main(void){ return exported_fn(2) & 0x7f; }\n",
    );
    let bald_out = t.link_to_ok("syms.bald", &[&o], &sdk.libs());

    let lld_out = t.path("syms.lld");
    let r = Command::new(ld64())
        .args(["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"])
        .arg("-o")
        .arg(&lld_out)
        .arg(&o)
        .args(sdk.libs())
        .args(["-syslibroot", &sdk.path])
        .output()
        .unwrap();
    skip_unless!(r.status.success(), "skipping: ld64.lld declined this link — symbol tables NOT compared");

    // Defined symbols only (lines that begin with an address), without
    // assembler temporaries.
    let defined = |p: &Path| -> Vec<String> {
        nm_with(&["-a"], p)
            .lines()
            .filter_map(|l| {
                let mut it = l.split_whitespace();
                let addr = it.next()?;
                if !addr.chars().all(|c| c.is_ascii_hexdigit()) {
                    return None;
                }
                let _kind = it.next()?;
                let name = it.next()?;
                (!name.starts_with('l') && !name.starts_with('L')).then(|| name.to_string())
            })
            .collect()
    };
    let ours = defined(&bald_out);
    let theirs = defined(&lld_out);
    assert!(!theirs.is_empty(), "ld64.lld defined nothing — the comparison is vacuous");
    let missing: Vec<&String> = theirs.iter().filter(|n| !ours.contains(n)).collect();
    assert!(
        missing.is_empty(),
        "bald's symbol table is missing what ld64 defines: {missing:?}\n  bald:   {ours:?}\n  ld64:   {theirs:?}"
    );
    for want in ["__mh_execute_header", "_helper", "_tbl0", "_exported_fn", "_main"] {
        assert!(ours.iter().any(|n| n == want), "missing {want} from bald's symbol table: {ours:?}");
    }
}

/// `___dso_handle` is synthesized by the linker, at the mach header.
#[test]
fn dso_handle_is_synthesized_at_the_mach_header() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    // C spells `___dso_handle` as `__dso_handle`. `volatile` stops clang
    // folding the comparison of two distinct externs to a constant.
    let o = t.cc(
        "dso.c",
        "extern char __dso_handle;\n\
         extern char _mh_execute_header;\n\
         int main(void){\n\
           volatile char *a = &__dso_handle;\n\
           volatile char *b = &_mh_execute_header;\n\
           return a == b ? 42 : 1; }\n",
    );
    let exe = t.link_ok(&[&o], &sdk.libs());
    assert_eq!(exit_code(&exe), Some(42), "___dso_handle does not point at the mach header");
}

/// Thread-locals of mixed alignment leave padding between the thread-local
/// sections, which is legal.
#[test]
fn thread_locals_with_mixed_alignment_link_and_run() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let o = t.cc(
        "tls.c",
        "_Thread_local char tc = 7;\n\
         _Thread_local __attribute__((aligned(16))) long long td16 = 0x1122334455667788LL;\n\
         _Thread_local int tz_a;\n\
         _Thread_local __attribute__((aligned(32))) double tz_b;\n\
         _Thread_local char tail = 3;\n\
         int main(void){\n\
           tz_a = 12345; tz_b = 2.5;\n\
           if (tc != 7) return 1;\n\
           if (td16 != 0x1122334455667788LL) return 2;\n\
           if (tz_a != 12345) return 3;\n\
           if (tz_b != 2.5) return 4;\n\
           if (tail != 3) return 5;\n\
           void *ps[5] = {&tc,&td16,&tz_a,&tz_b,&tail};\n\
           for (int i=0;i<5;i++) for (int j=i+1;j<5;j++) if (ps[i]==ps[j]) return 6;\n\
           return 42; }\n",
    );
    let exe = t.link_ok(&[&o], &sdk.libs());
    // 1-5 name the variable that read back wrong; 6 means two share an address.
    assert_eq!(exit_code(&exe), Some(42), "thread-locals read back wrong under a padded TLS layout");
}

/// `-framework` resolves, and so does a class the framework re-exports:
/// NSArray lives in CoreFoundation, which Foundation re-exports.
#[test]
fn objc_framework_and_reexported_classes_link_and_run() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let src = write_fixture(
        t.path("g.m"),
        r#"
#import <Foundation/Foundation.h>
int main(void) {
    @autoreleasepool {
        NSArray *a = @[@3, @1, @2];
        NSArray *sorted = [a sortedArrayUsingSelector:@selector(compare:)];
        if ([sorted count] != 3) return 1;
        if ([sorted[0] integerValue] != 1) return 2;
        NSString *s = [NSString stringWithFormat:@"%@", @"ok"];
        if (![s isEqualToString:@"ok"]) return 3;
        if (NSClassFromString(@"NSArray") == nil) return 4;
    }
    return 42;
}
"#,
    );
    let obj = t.path("g.o");
    // Xcode's compiler: a newer standalone LLVM can emit objc_msgSend stubs
    // this Xcode cannot consume.
    let cc = Command::new("xcrun")
        .arg("clang")
        .args(["-target", ARM64, "-isysroot", &sdk.path, "-fobjc-arc", "-O1", "-c"])
        .input_output(&src, &obj)
        .output()
        .unwrap();
    skip_unless!(cc.status.success(), "skipping: cannot compile Objective-C here");
    let exe = t.link_ok(&[&obj], &sdk.with(&["-syslibroot", &sdk.path, "-framework", "Foundation", "-lobjc"]));
    let result = run(&exe);
    assert_eq!(
        result.status.code(),
        Some(42),
        "Objective-C program misbehaved: {}",
        String::from_utf8_lossy(&result.stderr)
    );
}

/// A COMMON symbol referenced through the GOT gets a GOT slot of its own,
/// rather than GOT_LOAD resolving to the variable's contents.
#[test]
fn common_symbol_referenced_through_the_got_gets_a_slot() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    // -fcommon for tentative definitions; the other TU reaches them through
    // GOT_LOAD relocations.
    let flags = ["-isysroot", &sdk.path, "-fcommon", "-O1"];
    let a = t.cc_with("cg_a.c", "int global_lock;\nint other_common;\n", &flags);
    let b = t.cc_with(
        "cg_b.c",
        "extern int global_lock; extern int other_common;\n\
         int main(void){ global_lock = 40; other_common = 2;\n\
           return global_lock + other_common == 42 ? 42 : 1; }\n",
        &flags,
    );
    let exe = t.link_ok(&[&a, &b], &sdk.libs());
    assert_eq!(exit_code(&exe), Some(42), "a common symbol reached through the GOT read its own contents as a pointer");
}

/// One LC_LOAD_DYLIB per install name, even when two search paths resolve
/// the same library to different files.
#[test]
fn one_load_dylib_per_install_name() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let o = t.cc("dup.c", "int main(void){ return 42; }\n");
    let exe = t.link_ok(
        &[&o],
        &[&["-syslibroot", sdk.path.as_str()][..], &sdk.libs(), &["-lSystem", "-L", "/usr/lib"]].concat(),
    );
    assert_eq!(exit_code(&exe), Some(42));

    let names: Vec<String> = dylib_commands(&std::fs::read(&exe).unwrap())
        .into_iter()
        .filter(|c| c.cmd == LC_LOAD_DYLIB)
        .map(|c| c.name)
        .collect();
    let mut uniq = names.clone();
    uniq.sort();
    uniq.dedup();
    assert_eq!(names.len(), uniq.len(), "duplicate LC_LOAD_DYLIB entries: {names:?}");
}

/// `__bss` reads as zero at startup, in both fixup encodings. The bss is
/// larger than a page so it extends past the file-backed part of __DATA.
#[test]
fn bss_reads_as_zero_at_startup() {
    let Some((t, sdk)) = Md::with_native_sdk() else { return };
    let o = t.cc(
        "bss.c",
        "static char big_bss[300000];\n\
         static void *ptr_bss[512];\n\
         int main(void){\n\
           for (unsigned long i = 0; i < sizeof big_bss; i++)\n\
             if (big_bss[i]) return 1;\n\
           for (unsigned long i = 0; i < 512; i++)\n\
             if (ptr_bss[i]) return 2;\n\
           return 42; }\n",
    );
    for (label, extra) in [("chained", vec![]), ("classic", vec!["-no_fixup_chains"])] {
        let exe = t.link_to_ok(&format!("bss_{label}.out"), &[&o], &sdk.with(&extra));
        assert_eq!(
            exit_code(&exe),
            Some(42),
            "{label}: __bss was not zero at startup (1 = byte array, 2 = pointer array)"
        );
    }
}

/// Each mapped segment's file data follows the previous segment's, and no
/// segment maps more of the file than its own data: zerofill takes no file
/// space (as with ld64 and lld), so the file bytes a segment maps are never
/// another segment's, which would then show through as its bss.
#[test]
fn segment_file_ranges_follow_one_another() {
    let Some(t) = Md::with_tools() else { return };
    // Initialised data and a large bss make a zerofill tail in __DATA.
    let o = t.cc(
        "lock.c",
        "int init_data[64] = {1,2,3,4};\n\
         char big_bss[300000];\n\
         void *ptr_bss[512];\n\
         int _start(void){ return init_data[0] + big_bss[7] + (ptr_bss[3] != 0); }\n",
    );
    let exe = t.link_ok(&[&o], &["-static", "-e", "__start"]);

    let segs = segments(&std::fs::read(&exe).unwrap());
    let mapped: Vec<_> = segs.iter().filter(|s| s.name != "__PAGEZERO" && s.vmsize > 0).collect();
    assert!(mapped.len() >= 2, "expected several mapped segments, got {mapped:?}");
    let data = mapped.iter().find(|s| s.name == "__DATA").unwrap();
    assert!(data.filesize < 300_000, "__DATA's bss takes file space: {data:?}");
    for pair in mapped.windows(2) {
        let (before, after) = (pair[0], pair[1]);
        assert!(before.filesize <= before.vmsize, "{before:?}");
        assert_eq!(
            after.fileoff,
            before.fileoff + before.filesize,
            "segment {} does not follow {}'s file data: {mapped:?}",
            after.name,
            before.name
        );
    }
}

/// `-rpath` emits LC_RPATH and dyld finds an `@rpath` dylib through it;
/// an exception thrown across the boundary still unwinds.
#[test]
fn rpath_is_emitted_and_dyld_finds_the_dylib() {
    let Some((t, sdk)) = Md::with_native_cxx_sdk() else { return };
    let cpp = |name: &str, src: &str| t.cxx_with(name, src, &["-isysroot", &sdk.path, "-O1"]);
    let lib = cpp(
        "rp_lib.cpp",
        "#include <stdexcept>\n\
         __attribute__((visibility(\"default\"))) void lib_throw(int x){\n\
           if (x > 0) throw std::runtime_error(\"from dylib\"); }\n",
    );
    let mainobj = cpp(
        "rp_main.cpp",
        "#include <stdexcept>\n\
         void lib_throw(int);\n\
         int main(){ int c = 0;\n\
           try { lib_throw(1); } catch (const std::runtime_error &) { c = 1; }\n\
           try { lib_throw(1); } catch (const std::exception &) { c++; }\n\
           return c == 2 ? 42 : 1; }\n",
    );
    let libs = [&["-lc++"][..], &sdk.libs(), &["-syslibroot", sdk.path.as_str()]].concat();

    let dylib =
        t.link_to_ok("librp.dylib", &[&lib], &[&["-dylib", "-install_name", "@rpath/librp.dylib"][..], &libs].concat());
    let exe = t.link_to_ok("rp.out", &[&mainobj, &dylib], &[&["-rpath", "@executable_path"][..], &libs].concat());

    let rpaths = load_commands(&std::fs::read(&exe).unwrap()).iter().filter(|c| c.cmd == LC_RPATH).count();
    assert_eq!(rpaths, 1, "expected exactly one LC_RPATH, found {rpaths}");

    let result = run(&exe);
    assert_eq!(
        result.status.code(),
        Some(42),
        "dyld could not load the @rpath dylib, or unwinding across it failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn icf_deep_local_chains_keep_distinct_leaves_and_fold_clones() {
    use std::fmt::Write as _;
    let Some(t) = Md::with_tools() else { return };
    let depth = 64;
    let mut source = String::new();
    for (prefix, leaf) in [('a', 1), ('b', 2), ('c', 1)] {
        for i in (0..depth).rev() {
            let body = if i + 1 == depth { leaf.to_string() } else { format!("{prefix}{}()", i + 1) };
            writeln!(source, "__attribute__((noinline)) int {prefix}{i}(void) {{ return {body}; }}").unwrap();
        }
    }
    let object = t.cc("deep-icf.c", &source);
    for threads in ["--threads=1", "--threads=4"] {
        let image = t.link_ok(&[&object], &["-dylib", "--icf=all", threads]);
        let text = nm(&image);
        let symbols: HashMap<_, _> = text
            .lines()
            .filter_map(|line| {
                let mut fields = line.split_whitespace();
                let address = u64::from_str_radix(fields.next()?, 16).ok()?;
                fields.next()?;
                Some((fields.next()?, address))
            })
            .collect();
        let mut distinct = HashSet::new();
        for i in 0..depth {
            let a = symbols[format!("_a{i}").as_str()];
            let b = symbols[format!("_b{i}").as_str()];
            let c = symbols[format!("_c{i}").as_str()];
            assert!(distinct.insert(a), "different A depths folded");
            assert!(distinct.insert(b), "different depths or leaves folded");
            assert_eq!(a, c, "identical chains did not fold at depth {i}");
        }
    }
}

fn icf_library_flags<'a>(arch: &'a str, mode: &'a str) -> [&'a str; 10] {
    ["-arch", arch, "-dylib", "-platform_version", "macos", "11", "11", "-undefined", "dynamic_lookup", mode]
}

/// Turn every relocation of section `name` into a section-relative one
/// (the form Go's linker writes) whose field holds the input address `field`.
fn make_section_relative(path: &Path, name: &[u8], field: u64) {
    let mut bytes = std::fs::read(path).unwrap();
    let (mut at, mut ordinal) = (32, 0);
    for _ in 0..Le::get_at::<u32>(&bytes, 16) {
        let (cmd, size) = (Le::get_at::<u32>(&bytes, at), Le::get_at::<u32>(&bytes, at + 4) as usize);
        if cmd == 0x19 {
            for i in 0..Le::get_at::<u32>(&bytes, at + 64) as usize {
                let section = at + 72 + i * 80;
                ordinal += 1;
                if bytes[section..section + 16].split(|&b| b == 0).next() != Some(name) {
                    continue;
                }
                let (offset, relocs) =
                    (Le::get_at::<u32>(&bytes, section + 48), Le::get_at::<u32>(&bytes, section + 56));
                for k in 0..Le::get_at::<u32>(&bytes, section + 60) as usize {
                    let entry = relocs as usize + 8 * k;
                    let address = Le::get_at::<u32>(&bytes, entry) as usize;
                    let info = Le::get_at::<u32>(&bytes, entry + 4) & 0xf700_0000 | ordinal;
                    bytes[entry + 4..entry + 8].copy_from_slice(&info.to_le_bytes());
                    let place = offset as usize + address;
                    bytes[place..place + 8].copy_from_slice(&field.to_le_bytes());
                }
            }
        }
        at += size;
    }
    std::fs::write(path, bytes).unwrap();
}

/// Two section-relative pointers with equal fields name different offsets
/// of identical targets when those start at different input addresses:
/// the functions holding them must not fold.
#[test]
fn icf_section_relative_pointers_compare_their_target_offsets() {
    let Some(t) = Md::with_tools() else { return };
    let object = |name: &str, pad: usize| {
        let pad = "mov x0, #77\nret\n".repeat(pad);
        let path = t.compile(
            &["clang", "-target", ARM64],
            &format!("{name}.s"),
            &format!(
                ".section __DATA,__code,regular,pure_instructions\n.globl _pad{name}\n.p2align 3\n_pad{name}:\n{pad}\
                 .globl _U{name}\n_U{name}:\nadr x1, Lp\nldr x0, [x1]\nret\nnop\nLp: .quad _T{name}\n\
                 .globl _T{name}\n_T{name}:\nmov x0, #1\nret\nmov x0, #2\nret\nmov x0, #3\nret\nmov x0, #4\nret\n\
                 .subsections_via_symbols\n"
            ),
            &[],
        );
        make_section_relative(&path, b"__code", 0x30);
        path
    };
    let (a, b) = (object("A", 2), object("B", 0));
    let image = t.link_ok(&[&a, &b], &["-dylib", "--icf=all"]);
    assert_ne!(sym_addr(&image, "_UA"), sym_addr(&image, "_UB"), "pointers to different offsets folded");
}
