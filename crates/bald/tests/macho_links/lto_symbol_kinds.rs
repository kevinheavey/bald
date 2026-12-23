#![cfg(any(target_os = "linux", windows))]
//! Names whose meaning bitcode's symbol lists leave out: module assembly's
//! private and absolute symbols, and the libcalls of code generation.
use crate::support::{ld64, sdk_with_stubs};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::lld_pairs::Image;
use bald_test_support_macho::macho::{Md, assert_success, exports_text, llvm_tool, objdump_d};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

const ARCHES: [&str; 2] = ["arm64", "x86_64"];
const MODES: [&str; 2] = ["-flto=full", "-flto=thin"];
const N_EXT: u8 = 0x01;

struct Links {
    t: Md,
    root: PathBuf,
}

impl Links {
    fn new(symbols: &str) -> Option<Self> {
        let t = Md::with_tools()?;
        let root = sdk_with_stubs(&t, &[("c", symbols)]);
        Some(Self { t, root })
    }

    fn cc(&self, arch: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        let triple = format!("{arch}-apple-macos11");
        let mode = flags.concat().replace(['=', '-'], "");
        self.t.compile(&["clang", "-target", &triple, "-O1"], &format!("{name}_{arch}{mode}.c"), source, flags)
    }

    fn archive(&self, name: &str, members: &[&Path]) -> PathBuf {
        let path = self.t.path(name);
        llvm_tool("llvm-ar").arg("rcs").arg(&path).args(members).checked_output();
        path
    }

    fn link(&self, linker: &Path, arch: &str, args: &[&OsStr], out: &str) -> PathBuf {
        let out = self.t.path(out);
        assert_success(&ld64(linker, arch, &self.root, &out, args), &format!("{arch} {}", linker.display()));
        out
    }
}

/// `.private_extern` in module assembly shows only in the generated object;
/// the bitcode says nothing, which must not make the name visible again.
#[test]
fn module_assembly_private_extern_stays_private() {
    let Some(links) = Links::new("_unused") else { return };
    let source = "__asm__(\".section __DATA,__data\\n.globl _table\\n.private_extern _table\\n_table: .long 7\\n\\\n\
                  .globl _shown\\n_shown: .long 8\\n\\\n\
                  .globl _weak_table\\n.weak_definition _weak_table\\n.private_extern _weak_table\\n_weak_table: .long 9\\n\");\n\
                  extern int table, shown, weak_table;\nint api(void) { return table + shown + weak_table; }\n";
    for arch in ARCHES {
        for mode in MODES {
            let object = links.cc(arch, "table", source, &[mode]);
            let args = ["-dylib".as_ref(), object.as_os_str(), "-lSystem".as_ref()];
            for (who, linker) in [("lld", reference_lld_path(Flavor::Ld64Lld)), ("bald", bald_executable())] {
                let image = links.link(&linker, arch, &args, &format!("{who}_{arch}{mode}.dylib"));
                let exports = exports_text(&image);
                assert!(exports.contains("_api") && exports.contains("_shown"), "{who} {arch} {mode}: {exports}");
                assert!(!exports.contains("table"), "{who} {arch} {mode}: {exports}");
                for symbol in symbol_table(&std::fs::read(&image).unwrap()) {
                    assert!(
                        !symbol.name.ends_with("table") || symbol.n_type & N_EXT == 0,
                        "{who} {arch} {mode}: {symbol:?}"
                    );
                }
            }
        }
    }
}

/// An absolute symbol of module assembly is out of reach of PC-relative
/// code: the reference must go through the GOT, as in a native link.
#[test]
fn module_assembly_absolute_symbol_is_not_addressed_pc_relative() {
    let Some(links) = Links::new("_unused") else { return };
    let source = "__asm__(\".globl _limit\\n.set _limit, 0x1234\\n\");\nextern char limit;\n\
                  long api(void) { return (long)&limit; }\n";
    for arch in ARCHES {
        for mode in MODES {
            let object = links.cc(arch, "limit", source, &[mode]);
            let args = ["-dylib".as_ref(), object.as_os_str(), "-lSystem".as_ref()];
            let image = links.link(&bald_executable(), arch, &args, &format!("limit_{arch}{mode}.dylib"));
            let code = objdump_d(&image);
            let through_got = if arch == "arm64" { "ldr\t" } else { "movq\t" };
            assert!(
                code.lines().any(|line| line.contains(through_got) && !line.contains("%rsp, %rbp")),
                "{arch} {mode}: {code}"
            );
            assert_eq!(Image::read(&image).value("_limit"), 0x1234);
        }
    }
}

/// Code generation turns a cleared structure into a call to `___bzero` on
/// x86-64, a name LLVM 18 does not list as a libcall. The link's own bitcode
/// definition must answer it, from an object or an archive before libSystem,
/// as a native one does.
#[test]
fn bitcode_definition_answers_a_libcall_of_code_generation() {
    let Some(links) = Links::new("___bzero, ___divti3") else { return };
    let main = "struct S { long a[64]; };\nvoid clear(struct S *s) { *s = (struct S){0}; }\n\
                __int128 quotient(__int128 a, __int128 b) { return a / b; }\n";
    let library = "void __bzero(void *p, unsigned long n) { volatile char *c = p; while (n--) *c++ = 0; }\n\
                   __int128 __divti3(__int128 a, __int128 b) { return a - b; }\n";
    for main_mode in MODES {
        for library_mode in MODES {
            let main = links.cc("x86_64", "main", main, &[main_mode]);
            let member = links.cc("x86_64", "libcalls", library, &[library_mode, "-fno-builtin"]);
            for input in [member.clone(), links.archive(&format!("libcalls{main_mode}{library_mode}.a"), &[&member])] {
                let args = ["-dylib".as_ref(), main.as_os_str(), input.as_os_str(), "-lc".as_ref()];
                let args =
                    [&args[..], &["-exported_symbol", "_clear", "-exported_symbol", "_quotient"].map(OsStr::new)];
                let image = links.link(&bald_executable(), "x86_64", &args.concat(), "libcalls.dylib");
                let symbols = symbol_table(&std::fs::read(&image).unwrap());
                for name in ["___bzero", "___divti3"] {
                    let found: Vec<_> = symbols.iter().filter(|symbol| symbol.name == name).collect();
                    assert!(
                        !found.is_empty() && found.iter().all(|symbol| symbol.n_type & 0x0e != 0),
                        "{main_mode} main, {library_mode} {}: {name} must not be imported: {found:?}",
                        input.display()
                    );
                }
            }
        }
    }
}

/// Members of an earlier archive load in the order bitcode asks for them, as in LLD,
/// so the member asked for first provides the weak definition both carry.
/// libLTO lists the references in hash order.
#[test]
fn bitcode_references_load_archive_members_in_module_order() {
    let Some(links) = Links::new("_unused") else { return };
    let names = ["alpha", "bravo", "charlie", "delta", "echo", "foxtrot"];
    for arch in ARCHES {
        let members: Vec<_> = (names.iter().enumerate())
            .map(|(index, name)| {
                let source =
                    format!("__attribute__((weak)) int pick = {};\nint {name}(void) {{ return pick; }}\n", index + 1);
                links.cc(arch, name, &source, &[])
            })
            .collect();
        let members: Vec<_> = members.iter().map(PathBuf::as_path).collect();
        let archive = links.archive(&format!("libpick_{arch}.a"), &members);
        for mode in MODES {
            for first in 0..names.len() {
                let order: Vec<_> = (0..names.len()).map(|index| names[(first + index) % names.len()]).collect();
                let mut source = String::new();
                order.iter().for_each(|name| source += &format!("int {name}(void);\n"));
                source += "int main(void) { return 0";
                order.iter().for_each(|name| source += &format!(" + {name}()"));
                source += "; }\n";
                let main = links.cc(arch, &format!("main{first}"), &source, &[mode]);
                let args = [archive.as_os_str(), main.as_os_str(), "-lSystem".as_ref()];
                for (who, linker) in [("lld", reference_lld_path(Flavor::Ld64Lld)), ("bald", bald_executable())] {
                    let image = Image::read(&links.link(&linker, arch, &args, "pick"));
                    let picked = image.u32(image.value("_pick"));
                    assert_eq!(picked, first as u32 + 1, "{who} {arch} {mode}: {} is asked for first", names[first]);
                }
            }
        }
    }
}

/// Selecting archive members again for the generated code must not look at
/// the loaded members as if they came before the later inputs: `shared`,
/// which the first member needs, is the program's own.
#[test]
fn reselection_after_code_generation_keeps_later_inputs_definitions() {
    let Some(links) = Links::new("_unused") else { return };
    let duplicate = "int shared(void) { return 2; }\nint unwanted = 1;\n";
    let weak = format!("__attribute__((weak)) {duplicate}");
    for arch in ARCHES {
        for mode in MODES {
            let user = "int shared(void);\nint first(void) { return shared(); }\n";
            let user = links.cc(arch, "user", user, &[mode]);
            let main = "int first(void);\nint shared(void) { return 1; }\nint main(void) { return first(); }\n";
            let main = links.cc(arch, "sharing", main, &[mode]);
            for (kind, source) in [("strong", duplicate), ("weak", &weak)] {
                for flags in [&[][..], &[mode]] {
                    let other = links.cc(arch, kind, source, flags);
                    let archive = links.archive(&format!("{kind}_{arch}{mode}{}.a", flags.len()), &[&user, &other]);
                    let args = [archive.as_os_str(), main.as_os_str(), "-lSystem".as_ref()];
                    for linker in [reference_lld_path(Flavor::Ld64Lld), bald_executable()] {
                        let image = links.link(&linker, arch, &args, "reselected");
                        assert!(
                            !Image::read(&image).has("_unwanted"),
                            "{} {arch} {mode} {kind} {flags:?}",
                            linker.display()
                        );
                    }
                }
            }
        }
    }
}

/// A visible weak copy keeps the name exported although the prevailing copy
/// comes from a -load_hidden archive, also when LTO removed the visible one.
#[test]
fn visible_bitcode_copy_exports_a_weak_definition_of_a_hidden_archive() {
    let Some(links) = Links::new("_unused") else { return };
    let copy = |index: u32| {
        format!(
            "__attribute__((weak)) int both(void) {{ return {index}; }}\nint use{index}(void) {{ return both(); }}\n"
        )
    };
    for arch in ARCHES {
        let caller = links.cc(arch, "caller", "int use1(void);\nint api(void) { return use1(); }\n", &[]);
        let archive = links.archive(&format!("hidden_{arch}.a"), &[&links.cc(arch, "hidden", &copy(1), &[])]);
        let native = links.cc(arch, "native", &copy(3), &[]);
        for mode in MODES {
            let bitcode = links.cc(arch, "bitcode", &copy(2), &[mode]);
            for native in [None, Some(&native)] {
                let mut args =
                    vec!["-dylib".as_ref(), caller.as_os_str(), "-load_hidden".as_ref(), archive.as_os_str()];
                args.push(bitcode.as_os_str());
                args.extend(native.map(|path| path.as_os_str()));
                args.push("-lSystem".as_ref());
                for linker in [reference_lld_path(Flavor::Ld64Lld), bald_executable()] {
                    let exports = exports_text(&links.link(&linker, arch, &args, "hidden.dylib"));
                    let context = format!("{} {arch} {mode} {native:?}: {exports}", linker.display());
                    assert!(exports.contains("_both"), "{context}");
                    assert!(!exports.contains("_use1"), "{context}");
                }
            }
        }
    }
}
