// Mach-O patches are Unix-only (bald-macho-patch-proof).
#![cfg(unix)]
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{read_at_vmaddr, section, segments, symbol_table};
use bald_test_support_macho::macho::{Md, have_tools};
use std::process::Command;

struct Project {
    t: Md,
    auth: bool,
    chained: bool,
}
impl Project {
    fn object(&self, name: &str, source: &str) -> std::path::PathBuf {
        self.t.cc_for(if self.auth { "arm64e-apple-macos13" } else { "arm64-apple-macos13" }, name, source)
    }
    fn helper(&self, nops: usize, adr: bool) {
        let path = self.object(
            "helper.s",
            &format!(
                ".text\n.globl _helper\n.private_extern _helper\n_helper:\n{}\nret\n{}\n\
             .data\n.p2align 3\n.globl _own\n_own: .quad _helper\n.subsections_via_symbols\n",
                if adr { "adr x0, _helper" } else { "mov w0,#42" },
                "nop\n".repeat(nops),
            ),
        );
        if self.auth {
            // Cross assemblers do not all support @AUTH. Encode the same
            // authenticated-pointer relocation and signing bits explicitly.
            let mut bytes = std::fs::read(&path).unwrap();
            let data = section(&bytes, "__data").unwrap();
            assert_eq!(data.nreloc, 1);
            let at = data.reloff as usize + 4;
            let info = Le::get_at::<u32>(&bytes, at);
            bytes[at..at + 4].copy_from_slice(&((info & 0x0fff_ffff) | (11 << 28)).to_le_bytes());
            let at = data.file_offset as usize;
            bytes[at..at + 8].copy_from_slice(&(0xbeefu64 << 32 | 1 << 48 | 2 << 49).to_le_bytes());
            std::fs::write(path, bytes).unwrap();
        }
    }
    fn link(&self, fresh: bool) -> (Vec<u8>, String) {
        let out = self.t.path(if fresh { "fresh" } else { "out" });
        let result = Command::new(bald_executable())
            .args(["--no-fork", "--threads=1", "--stats", "--incremental", "-dylib", "-arch"])
            .arg(if self.auth { "arm64e" } else { "arm64" })
            .args(["-platform_version", "macos", "13", "13", "-install_name", "/self.dylib"])
            .arg(if self.chained { "-fixup_chains" } else { "-no_fixup_chains" })
            .arg("-o")
            .arg(&out)
            .args([self.t.path("helper.o"), self.t.path("anchor.o"), self.t.path("caller.o")])
            .env("BALD_CACHE", if fresh { "0".into() } else { self.t.path("cache").into_os_string() })
            .checked_output();
        (std::fs::read(out).unwrap(), String::from_utf8(result.stderr).unwrap())
    }
    fn verify(&self, image: &[u8], adr: bool) {
        let symbols = symbol_table(image);
        let address = |name: &str| symbols.iter().find(|s| s.name == name).unwrap().n_value;
        let base = segments(image).iter().find(|s| s.name == "__TEXT").unwrap().vmaddr;
        let pointer = |name: &str, auth: bool| {
            let field = read_at_vmaddr(image, address(name), 8).unwrap();
            let value = Le::get_at::<u64>(&field, 0);
            if !self.chained {
                value
            } else if auth {
                assert_ne!(value >> 63, 0);
                assert_eq!(value >> 32 & 0x7ffff, 0x5beef);
                base + u64::from(value as u32)
            } else if self.auth {
                base + (value & ((1 << 43) - 1))
            } else {
                base + (value & ((1 << 36) - 1))
            }
        };
        let outside = pointer("_ptr", false);
        assert_eq!(pointer("_own", self.auth), outside, "own and external pointers disagree");
        if adr {
            let mut body = outside;
            // An entry thunk may precede the physical function body.
            let word = Le::get_at::<u32>(&read_at_vmaddr(image, body, 4).unwrap(), 0);
            if word & 0xfc00_0000 == 0x1400_0000 {
                body = body.wrapping_add_signed(i64::from((word << 6) as i32 >> 4));
            }
            let word = Le::get_at::<u32>(&read_at_vmaddr(image, body, 4).unwrap(), 0);
            assert_eq!(word & 0x9f00_0000, 0x1000_0000, "expected ADR");
            let delta = bald_aarch64_encoding::adr_immediate(word);
            assert_eq!(body.wrapping_add_signed(delta), outside, "ADR disagrees with external pointer");
        }
    }
}

fn exercise(auth: bool, adr: bool, introduce_adr: bool) {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: LLVM Mach-O tools unavailable");
    for chained in [false, true] {
        if auth && !chained {
            continue;
        }
        let p = Project { t: Md::new(), auth, chained };
        p.object("anchor.s", ".text\n.globl _anchor\n_anchor: ret\n.subsections_via_symbols\n");
        p.object("caller.s", ".text\n.globl _caller\n_caller: b _helper\n.data\n.p2align 3\n.globl _ptr\n_ptr: .quad _helper\n.subsections_via_symbols\n");
        for (step, nops) in [2, 160, 400, 2].into_iter().enumerate() {
            let adr = adr && (!introduce_adr || step >= 2);
            p.helper(nops, adr);
            let (image, log) = p.link(false);
            p.verify(&image, adr);
            let (fresh, _) = p.link(true);
            p.verify(&fresh, adr);
            if step > 0 {
                assert!(log.contains("patch-link"), "{log}");
            }
            let (_, log) = p.link(false);
            assert!(log.contains("null-link"), "{log}");
        }
    }
}

#[test]
fn arm64_assembler_resolved_adr_keeps_function_pointer_identity() {
    exercise(false, true, false);
    exercise(false, true, true);
}
#[test]
fn arm64e_authenticated_own_pointers_follow_entry_thunks() {
    exercise(true, false, false);
}

/// A function that moves leaves a jump where other objects reach it. Its
/// other names went to the code, so two names of one function compared
/// unequal.
#[test]
fn every_name_of_a_moved_function_keeps_one_address() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: LLVM Mach-O tools unavailable");
    for arch in ["arm64", "x86_64"] {
        for alias in [".globl _alias\n_alias:", "_alias:", ".globl _alias\n.set _alias, _helper"] {
            let t = Md::new();
            let object = |name: &str, source: &str| {
                t.cc_for(&format!("{arch}-apple-macos11"), name, &format!("{source}\n.subsections_via_symbols\n"))
            };
            let inputs = |nops: usize| {
                [
                    object(
                        "helper.s",
                        &format!(
                            ".text\n.p2align 4\n.globl _helper\n_helper:\n{alias}\n{}ret\n\
                             .data\n.p2align 3\n.globl _own, _other\n_own: .quad _helper\n_other: .quad _alias",
                            "nop\n".repeat(nops)
                        ),
                    ),
                    object("anchor.s", ".text\n.p2align 4\n.globl _anchor\n_anchor: ret"),
                    object("caller.s", ".data\n.p2align 3\n.globl _ptr\n_ptr: .quad _helper"),
                ]
            };
            for (step, nops) in [20, 160, 400, 20].into_iter().enumerate() {
                let result = Command::new(bald_executable())
                    .args(["--no-fork", "--threads=1", "--stats", "--incremental", "-dylib", "-arch", arch])
                    .args(["-platform_version", "macos", "11", "11", "-install_name", "/self.dylib"])
                    .arg("-no_fixup_chains")
                    .arg("-o")
                    .arg(t.path("out"))
                    .args(inputs(nops))
                    .env("BALD_CACHE", t.path("cache"))
                    .checked_output();
                let log = String::from_utf8(result.stderr).unwrap();
                assert!(step == 0 || log.contains("patch-link"), "{arch} {alias} {nops}: {log}");
                let image = std::fs::read(t.path("out")).unwrap();
                let symbols = symbol_table(&image);
                let address = |name: &str| symbols.iter().find(|s| s.name == name).unwrap().n_value;
                let pointer = |name: &str| Le::get_at::<u64>(&read_at_vmaddr(&image, address(name), 8).unwrap(), 0);
                assert_eq!(pointer("_own"), pointer("_ptr"), "{arch} {alias} {nops}");
                assert_eq!(pointer("_other"), pointer("_ptr"), "{arch} {alias} {nops}");
                if alias.starts_with(".globl") {
                    assert_eq!(address("_alias"), address("_helper"), "{arch} {alias} {nops}");
                }
            }
        }
    }
}
