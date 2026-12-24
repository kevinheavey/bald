#![cfg(target_os = "linux")]

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::uncached_in;
use std::process::Command;

#[test]
fn tls_relocation_in_non_alloc_section_is_malformed_input() {
    let dir = std::env::temp_dir().join(format!("bald-tls-nonalloc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (name, rtype) in [("ld", "R_X86_64_TLSLD"), ("gd", "R_X86_64_TLSGD"), ("desc", "R_X86_64_GOTPC32_TLSDESC")] {
        let source = format!(
            ".globl _start\n.text\n_start: ret\n.section .tdata,\"awT\",@progbits\ntv: .long 1\n\
             .section .debug_info,\"\",@progbits\n.reloc ., {rtype}, tv\n.long 0\n"
        );
        std::fs::write(dir.join(format!("{name}.s")), source).unwrap();
        let object = format!("{name}.o");
        assert!(
            Command::new("as")
                .current_dir(&dir)
                .args([&format!("{name}.s"), "-o", &object])
                .status()
                .unwrap()
                .success()
        );
        for (personality, head) in [("ld.bfd", "error[invalid-input]: "), ("ld.lld", "error: ")] {
            let out = uncached_in(bald_executable(), &dir)
                .args(["-flavor", personality, "-static", &object, "-o", "out"])
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success(), "{rtype} {personality}");
            assert!(
                stderr.contains(head) && stderr.contains(&format!("{object}:(.debug_info+0x0): relocation {rtype}")),
                "{stderr}"
            );
        }
    }
}
