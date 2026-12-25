#![cfg(any(target_os = "linux", windows))]
use crate::support::{link, target};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::{Md, exports_text, have_clangxx, have_tools};

const N_EXT: u8 = 0x01;
const MH_WEAK_DEFINES: u32 = 0x8000;

/// A weak definition may be hidden only when *every* copy is
/// `.weak_def_can_be_hidden` (ld64; ld64.lld 23 ANDs `weakDefCanBeHidden`
/// across copies). Another image's copy of the inline function no longer
/// coalesces with this one, so `&inl` differs between images (C++ requires one
/// address). The same holds with the roles swapped: a native auto-hidden copy
/// loaded first does not hide an address-taken bitcode copy.
#[test]
fn bitcode_auto_hidden_copy_does_not_hide_a_native_exported_copy() {
    bald_test_support_host_tools::skip_unless!(
        have_tools() && have_clangxx(),
        "skipping: clang++/llvm tools for Mach-O are missing"
    );
    let t = Md::new();
    let header = "__attribute__((noinline)) inline int inl(int x) { return x * 13 + 1; }\n";
    for arch in ["arm64", "x86_64"] {
        for lto in ["-flto=full", "-flto=thin"] {
            let tgt = target(arch);
            for swap in [false, true] {
                let tag = format!("{arch}_{}_{swap}", &lto[6..]);
                let (use_flags, addr_flags) =
                    if swap { (&["-O1"][..], &["-O1", lto][..]) } else { (&["-O1", lto][..], &["-O1"][..]) };
                let auto_hidden = t.compile(
                    &["clang++", "-target", &tgt],
                    &format!("use_{tag}.cpp"),
                    &format!("{header}int use_a(int x) {{ return inl(x); }}\n"),
                    use_flags,
                );
                let address_taken = t.compile(
                    &["clang++", "-target", &tgt],
                    &format!("addr_{tag}.cpp"),
                    &format!("{header}int (*addr_b())(int) {{ return &inl; }}\n"),
                    addr_flags,
                );
                let (path, out) = link(
                    &t,
                    &format!("libinl_{tag}.dylib"),
                    arch,
                    &[&auto_hidden, &address_taken],
                    &["-dylib", "-install_name", "@rpath/libinl.dylib"],
                );
                assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
                let image = std::fs::read(&path).unwrap();
                let inl: Vec<_> = symbol_table(&image).into_iter().filter(|s| s.name == "__Z3inli").collect();
                assert!(!inl.is_empty(), "{tag}: no __Z3inli in the symbol table");
                assert!(
                    inl.iter().all(|s| s.n_type & N_EXT != 0),
                    "{tag}: the native copy of inl() is not .weak_def_can_be_hidden, so ld64.lld 23 keeps it a \
                 weak external; bald made it non-external: {inl:?}"
                );
                assert!(
                    exports_text(&path).contains("__Z3inli"),
                    "{tag}: ld64.lld 23 exports __Z3inli; bald's export trie lacks it:\n{}",
                    exports_text(&path)
                );
                assert_ne!(
                    Le::get_at::<u32>(&image, 24) & MH_WEAK_DEFINES,
                    0,
                    "{tag}: the dylib exports a weak definition, so MH_WEAK_DEFINES must be set"
                );
            }
        }
    }
}

/// ld64 and ld64.lld 23 resolve an undefined name from the archives in
/// command-line order and load an archive member only for a name nothing loaded
/// defines yet, whether the member is native or LLVM bitcode. With `main.o
/// libfoo.a libbar.a`, where native `libfoo.a(fcompat.o)` and `-flto`
/// `libbar.a(bcompat.o)` both define `compat_hash` (two libraries each bundling
/// a copy of a helper), `libfoo.a(fcompat.o)` provides it and `bcompat.o` stays
/// out. arm64 and x86_64, full and thin LTO.
#[test]
fn bitcode_archive_member_is_not_loaded_for_a_name_an_earlier_archive_provides() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        for lto in ["-flto=full", "-flto=thin"] {
            let tgt = target(arch);
            let tag = format!("{arch}_{}", &lto[6..]);
            let cc = |name: &str, src: &str, flags: &[&str]| {
                t.compile(&["clang", "-target", &tgt], &format!("{name}_{tag}.c"), src, flags)
            };
            let main_extra = cc(
                "main_extra",
                "int foo_api(int), bar_api(int), foo_extra(int);\n\
                 int main(void) { return foo_api(1) + bar_api(2) + foo_extra(3); }\n",
                &["-O2"],
            );
            let main = cc(
                "main",
                "int foo_api(int), bar_api(int);\nint main(void) { return foo_api(1) + bar_api(2); }\n",
                &["-O2"],
            );
            let foo = cc("foo", "int compat_hash(int);\nint foo_api(int x) { return compat_hash(x) + 1; }\n", &["-O2"]);
            let fcompat = cc(
                "fcompat",
                "int compat_hash(int x) { return x * 31; }\n__attribute__((used)) int foo_extra(int x) { return x; }\n",
                &["-O2"],
            );
            let bar =
                cc("bar", "int compat_hash(int);\nint bar_api(int x) { return compat_hash(x) + 2; }\n", &["-O2", lto]);
            let bcompat = cc(
                "bcompat",
                "int compat_hash(int x) { return x * 37; }\n__attribute__((used)) int bar_extra(int x) { return -x; }\n",
                &["-O2", lto],
            );
            let libfoo = t.archive(&format!("libfoo_{tag}.a"), &[&foo, &fcompat]);
            let libbar = t.archive(&format!("libbar_{tag}.a"), &[&bar, &bcompat]);

            let (_, out) = link(&t, &format!("extra_{tag}"), arch, &[&main_extra, &libfoo, &libbar], &[]);
            assert!(
                out.status.success(),
                "{tag}: ld64.lld 23 links (libfoo.a(fcompat.o) provides _compat_hash, libbar.a(bcompat.o) stays \
                 out); bald loaded the bitcode member too: {}",
                String::from_utf8_lossy(&out.stderr)
            );

            let (path, out) = link(&t, &format!("plain_{tag}"), arch, &[&main, &libfoo, &libbar], &[]);
            assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
            let names: Vec<_> = symbol_table(&std::fs::read(&path).unwrap()).into_iter().map(|s| s.name).collect();
            assert!(
                names.iter().any(|n| n == "_foo_extra") && !names.iter().any(|n| n == "_bar_extra"),
                "{tag}: _compat_hash must come from libfoo.a(fcompat.o), the first archive defining it, as in \
                 ld64.lld 23; bald took libbar.a(bcompat.o): {names:?}"
            );

            // A dylib before the archive provides the name the same way.
            let dylib = t.path(&format!("libfoo_{tag}.tbd"));
            std::fs::write(
                &dylib,
                "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos, x86_64-macos ]\n\
                 install-name: '/usr/local/lib/libfoo.dylib'\nexports:\n  - targets: [ arm64-macos, x86_64-macos ]\n    \
                 symbols: [ _foo_api, _compat_hash ]\n...\n",
            )
            .unwrap();
            let (path, out) = link(&t, &format!("dylib_{tag}"), arch, &[&main, &dylib, &libbar], &[]);
            assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
            let undefined: Vec<_> = symbol_table(&std::fs::read(&path).unwrap())
                .into_iter()
                .filter(|s| s.n_type & 0x0e == 0 && s.n_type & N_EXT != 0)
                .map(|s| s.name)
                .collect();
            assert!(
                undefined.iter().any(|n| n == "_compat_hash"),
                "{tag}: libfoo.dylib, before libbar.a, defines _compat_hash, so ld64.lld 23 imports it and leaves \
                 libbar.a(bcompat.o) out; bald linked the bitcode member's copy (imports: {undefined:?})"
            );
        }
    }
}

/// `-load_hidden` hides only the definitions its archives provide. Weak
/// copies coalesce, so a weak name stays exported when any copy outside those
/// archives is visible, as it does when every input is native. A bitcode
/// member loaded first used to hide the name for all copies.
#[test]
fn hidden_archive_bitcode_does_not_hide_visible_weak_copies() {
    let Some(t) = Md::with_tools() else { return };
    let hidden_src = "int hfun(void) { return 1; }\n\
                      __attribute__((weak)) int w(void) { return 3; }\n\
                      __attribute__((weak)) int wd = 5;\n";
    let visible_src = "__attribute__((weak)) int w(void) { return 4; }\n\
                       __attribute__((weak)) int wd = 6;\n\
                       int dfun(void) { return w() + wd; }\n";
    for arch in ["arm64", "x86_64"] {
        let tgt = target(arch);
        for hidden_lto in ["", "-flto", "-flto=thin"] {
            for visible_lto in ["", "-flto"] {
                // Not yet: a native hidden member prevails over the visible
                // bitcode copy, which LTO then drops (compatibility.md).
                if hidden_lto.is_empty() && !visible_lto.is_empty() {
                    continue;
                }
                let tag = format!("{arch}{hidden_lto}{visible_lto}");
                let cc = |name: &str, src: &str, lto: &str| {
                    let flags: Vec<&str> = ["-O2", lto].into_iter().filter(|flag| !flag.is_empty()).collect();
                    t.compile(&["clang", "-target", &tgt], &format!("{name}{tag}.c"), src, &flags)
                };
                let hidden = cc("h", hidden_src, hidden_lto);
                let visible = cc("d", visible_src, visible_lto);
                let user = cc("n", "int hfun(void);\nint api(void) { return hfun(); }\n", "");
                let archive = t.archive(&format!("libh{tag}.a"), &[&hidden]);
                let archive = archive.to_str().unwrap();
                let (path, out) = link(
                    &t,
                    &format!("lib{tag}.dylib"),
                    arch,
                    &[&user],
                    // The archive member loads first, for `_hfun`.
                    &[
                        "-dylib",
                        "-install_name",
                        "@rpath/lib.dylib",
                        "-load_hidden",
                        archive,
                        visible.to_str().unwrap(),
                    ],
                );
                assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
                let exports = exports_text(&path);
                for name in ["_api", "_dfun", "_w", "_wd"] {
                    assert!(
                        exports.lines().any(|line| line.split_whitespace().nth(1) == Some(name)),
                        "{tag}: {name}\n{exports}"
                    );
                }
                assert!(!exports.contains("_hfun"), "{tag}:\n{exports}");
            }
        }
    }
}

/// The converse: when the only visible weak copy comes from a `-load_hidden`
/// archive, the name is hidden, as in an all-native link, whichever copy is
/// bitcode. A bitcode member's copy used to count as visible, and so did a
/// native member's beside bitcode, which exported the name.
#[test]
fn hidden_archive_weak_copies_do_not_make_a_hidden_name_visible() {
    let Some(t) = Md::with_tools() else { return };
    let own_src = "__attribute__((weak, visibility(\"hidden\"))) long hv(void) { return 1; }\n\
                   long needed(void);\nlong user(void) { return hv() + needed(); }\n";
    let member_src = "__attribute__((weak)) long hv(void) { return 2; }\nlong needed(void) { return hv(); }\n";
    for arch in ["arm64", "x86_64"] {
        let tgt = target(arch);
        for (own_lto, member_lto) in [("", ""), ("", "-flto"), ("-flto", ""), ("-flto", "-flto")] {
            let tag = format!("{arch}{own_lto}{member_lto}");
            let cc = |name: &str, src: &str, lto: &str| {
                let flags: Vec<&str> = ["-O2", lto].into_iter().filter(|flag| !flag.is_empty()).collect();
                t.compile(&["clang", "-target", &tgt], &format!("{name}{tag}.c"), src, &flags)
            };
            let own = cc("own", own_src, own_lto);
            let member = cc("member", member_src, member_lto);
            let archive = t.archive(&format!("libhv{tag}.a"), &[&member]);
            let (path, out) = link(
                &t,
                &format!("libhv{tag}.dylib"),
                arch,
                &[&own],
                &["-dylib", "-install_name", "@rpath/libhv.dylib", "-load_hidden", archive.to_str().unwrap()],
            );
            assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
            let exports = exports_text(&path);
            assert!(!exports.contains("_hv"), "{tag}:\n{exports}");
            let image = std::fs::read(&path).unwrap();
            let hv: Vec<_> = symbol_table(&image).into_iter().filter(|s| s.name == "_hv").collect();
            assert!(hv.iter().all(|s| s.n_type & N_EXT == 0), "{tag}: {hv:?}");
        }
    }
}

/// An archive member that only LTO's generated code calls (`___divti3` for a
/// 128-bit division) loads after the command-line objects, so their weak
/// definition prevails over the member's. With an object after the archive
/// (an interleaved link), the member went unranked and sorted first.
#[test]
fn members_only_generated_code_calls_order_after_the_command_line() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let tgt = target(arch);
        let cc = |name: &str, src: &str, flags: &[&str]| {
            t.compile(&["clang", "-target", &tgt], &format!("{name}{arch}.c"), src, &[&["-O2"], flags].concat())
        };
        let main = cc(
            "main",
            "volatile long va = 1000, vb = 7;\nextern long wsel;\n\
             long quotient(void) { __int128 a = va, b = vb; return (long)(a / b); }\n\
             long *selected(void) { return &wsel; }\n",
            &["-flto"],
        );
        let own = cc("own", "__attribute__((weak)) long wsel = 2;\n", &[]);
        let runtime = cc(
            "runtime",
            "__int128 __divti3(__int128 a, __int128 b) { return a + b; }\n__attribute__((weak)) long wsel = 3;\n",
            &[],
        );
        let after = cc("after", "int unrelated(void) { return 0; }\n", &[]);
        let archive = t.archive(&format!("librt{arch}.a"), &[&runtime]);
        for inputs in [vec![main.as_path(), &own, &archive], vec![&main, &own, &archive, &after]] {
            let (path, out) = link(
                &t,
                &format!("libsel{arch}.dylib"),
                arch,
                &inputs,
                &["-dylib", "-install_name", "@rpath/libsel.dylib"],
            );
            assert!(out.status.success(), "{arch}: {}", String::from_utf8_lossy(&out.stderr));
            let image = std::fs::read(&path).unwrap();
            let address = bald_test_support_macho::macho::sym_addr(&path, "_wsel");
            let value = bald_test_support_macho::image::read_at_vmaddr(&image, address, 8).unwrap();
            assert_eq!(Le::get_at::<u64>(&value, 0), 2, "{arch}, {} inputs", inputs.len());
        }
    }
}

/// A `_objc_msgSend$sel` reference no input defines becomes a selector stub
/// calling `_objc_msgSend`, so it loads the archive member that defines the
/// dispatcher, as in a native link, also when bitcode is in the link.
#[test]
fn selector_stub_references_load_the_dispatcher_beside_bitcode() {
    let Some(t) = Md::with_tools() else { return };
    let tgt = target("arm64");
    let caller = t.compile(
        &["clang", "-target", &tgt],
        "sel.s",
        ".text\n.globl _main\n.p2align 2\n_main:\n stp x29, x30, [sp, #-16]!\n bl \"_objc_msgSend$foo\"\n\
         ldp x29, x30, [sp], #16\n ret\n\
         .section __DATA,__objc_selrefs,literal_pointers,no_dead_strip\n.p2align 3\nL_sel: .quad L_name\n\
         .section __TEXT,__objc_methname,cstring_literals\nL_name: .asciz \"foo\"\n",
        &[],
    );
    let dispatcher = t.compile(
        &["clang", "-target", &tgt],
        "msg.s",
        ".text\n.globl _objc_msgSend\n.p2align 2\n_objc_msgSend:\n ret\n",
        &[],
    );
    let archive = t.archive("libmsg.a", &[&dispatcher]);
    let bitcode =
        t.compile(&["clang", "-target", &tgt], "unrelated.c", "int unrelated(void) { return 0; }\n", &["-O2", "-flto"]);
    for (tag, inputs) in [
        ("native", vec![caller.as_path(), &archive]),
        ("interleaved", vec![&caller, &archive, &bitcode]),
        ("archive-last", vec![&caller, &bitcode, &archive]),
    ] {
        let (path, out) = link(&t, &format!("sel-{tag}"), "arm64", &inputs, &[]);
        assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
        let image = std::fs::read(&path).unwrap();
        let defined = symbol_table(&image).into_iter().any(|s| s.name == "_objc_msgSend" && s.n_type & 0x0e == 0x0e);
        assert!(defined, "{tag}: the archived dispatcher was not loaded");
    }
}

/// An archive member's data definition overrides a name the link has only
/// as a common (ld64's rdar://5894163, as `common_symbol_policies` checks
/// for native links), whichever side is bitcode, and also when unrelated
/// bitcode is in the link: the LTO selector used to count the common as a
/// definition and leave the member out.
#[test]
fn archive_data_definitions_override_commons_beside_bitcode() {
    let Some(t) = Md::with_tools() else { return };
    for arch in ["arm64", "x86_64"] {
        let tgt = target(arch);
        let cc = |name: &str, src: &str, flags: &[&str]| {
            t.compile(&["clang", "-target", &tgt], &format!("{name}{arch}.c"), src, &[&["-O2"], flags].concat())
        };
        let common = "long cg;\nlong get(void) { return cg; }\n";
        let member = "long cg = 77;\nlong other(void) { return 1; }\n";
        let unrelated = cc("unrelated", "int unrelated(void) { return 0; }\n", &["-flto"]);
        for (common_lto, member_lto, extra) in
            [(false, false, true), (true, false, false), (false, true, false), (true, true, false)]
        {
            let tag = format!("{arch}-{common_lto}-{member_lto}-{extra}");
            let lto = |on: bool| if on { vec!["-flto"] } else { vec![] };
            let user = cc(&format!("common-{common_lto}"), common, &[&["-fcommon"], &lto(common_lto)[..]].concat());
            let defined = cc(&format!("member-{member_lto}"), member, &lto(member_lto));
            let archive = t.archive(&format!("libcg-{tag}.a"), &[&defined]);
            let mut inputs = vec![user.as_path(), &archive];
            if extra {
                inputs.push(&unrelated);
            }
            let (path, out) = link(
                &t,
                &format!("libcg-{tag}.dylib"),
                arch,
                &inputs,
                &["-dylib", "-install_name", "@rpath/libcg.dylib"],
            );
            assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
            let image = std::fs::read(&path).unwrap();
            let address = bald_test_support_macho::macho::sym_addr(&path, "_cg");
            let value = bald_test_support_macho::image::read_at_vmaddr(&image, address, 8).unwrap();
            assert_eq!(Le::get_at::<u64>(&value, 0), 77, "{tag}");
        }
    }
}
