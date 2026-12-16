//! A patch that moves a guard table rebinds its PDB public too.
use crate::support::pdb_publics;
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, has, read_at_rva, tools};
use std::process::Command;

const CONFIG: &str = ".text\ncheck: ret\ndispatch: ret\n.data\n.p2align 3\n\
.globl __guard_check_icall_fptr\n__guard_check_icall_fptr: .quad check\n\
.globl __guard_dispatch_icall_fptr\n__guard_dispatch_icall_fptr: .quad dispatch\n\
.section .rdata,\"dr\"\n.p2align 3\n.globl _load_config_used\n_load_config_used:\n.long 280\n.zero 108\n\
.quad __guard_check_icall_fptr\n.quad __guard_dispatch_icall_fptr\n.quad __guard_fids_table\n\
.quad __guard_fids_count\n.long 0x10500\n.zero 148\n";

/// The load configuration's guard function table, as an RVA.
fn fids_table(image: &std::path::Path) -> u64 {
    let file = std::fs::read(image).unwrap();
    let read32 = |at: usize| u32::from_le_bytes(file[at..at + 4].try_into().unwrap());
    let directory = read32(0x3c) as usize + 24 + 112 + 10 * 8;
    let config = read_at_rva(image, u64::from(read32(directory)), 0x88);
    u64::from_le_bytes(config[0x80..0x88].try_into().unwrap()) - 0x1_4000_0000
}

#[test]
fn a_moved_guard_function_table_moves_its_public() {
    skip_unless!(tools() && has("llvm-pdbutil"));
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let config = t.cc_target(target, "config.s", CONFIG);
    let mut first = None;
    for (generation, functions) in [2, 40].into_iter().enumerate() {
        let mut code: String = (0..functions).map(|i| format!("int t{i}(int x) {{ return x * {i} + 7; }}\n")).collect();
        code.push_str("int (*volatile table[])(int) = {");
        code.extend((0..functions).map(|i| format!("t{i},")));
        code.push_str("};\nint entry(void) { return table[0](1); }\n");
        let code = t.cc_flags(target, "code.c", &code, &["-Xclang", "-cfguard"]);
        let link = |fresh: bool| {
            let name = if fresh { "fresh" } else { "warm" };
            let output = Command::new(bald_executable())
                .args(bald_test_support_incremental::SERIAL_STATS)
                .args(crate::support::CONSOLE)
                .args(["/debug", "/guard:cf", "/opt:noref,noicf"])
                .arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()))
                .args([&code, &config])
                .env("BALD_CACHE", if fresh { "0".into() } else { t.path("warm.cache").into_os_string() })
                .output()
                .unwrap();
            let log = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "generation {generation}: {log}");
            log
        };
        let log = link(false);
        if generation > 0 {
            assert!(log.contains("patch-link"), "{log}");
        }
        link(true);
        // The table outgrows its place and moves.
        let moved = fids_table(&t.path("warm.exe"));
        assert_ne!(first.replace(moved), Some(moved), "generation {generation}: the table stayed");
        let [warm, fresh] = pdb_publics(&t);
        for (image, publics) in [("warm.exe", warm), ("fresh.exe", fresh)] {
            let table = fids_table(&t.path(image));
            assert_eq!(publics["__guard_fids_table"].0, table, "generation {generation} {image}");
        }
    }
}
