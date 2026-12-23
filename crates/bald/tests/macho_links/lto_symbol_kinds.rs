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
