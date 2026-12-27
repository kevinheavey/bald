//! LLD's LoongArch PCALA calls use the PLT even for STT_NOTYPE.
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::{clang_object, read_at_va, readelf_stdout};
use bald_test_support_host_tools::{clang_targets, skip_unless};
use std::process::Command;

#[test]
fn pcala_jirl_shared() {
    let targets = ["loongarch32-unknown-elf", "loongarch64-unknown-elf"];
    skip_unless!(clang_targets(&targets));
    let dir = tempfile::tempdir().unwrap();
    let link = |flavor: &str| {
        Command::new(bald_executable())
            .current_dir(dir.path())
            .args(["--flavor", flavor, "-shared", "-T", "layout.ld", "in.o", "-o", "out.so"])
            .output()
            .unwrap()
    };
    // Separate the two pages and force a carry into the high part.
    std::fs::write(
        dir.path().join("layout.ld"),
        "SECTIONS { .plt 0x234800 : { *(.plt) } .text 0x432000 : { *(.text) } }",
    )
    .unwrap();
    for arch in targets {
        for low in ["jirl $zero, $t0, %pc_lo12(bar)", "ld.w $t0, $t0, %pc_lo12(bar)"] {
            let source = format!(".text\npcalau12i $t0, %pc_hi20(bar)\n{low}\n");
            clang_object(&dir.path().join("in.s"), &source, &["-target", arch]);
            let result = link("ld.lld");
            let err = String::from_utf8_lossy(&result.stderr);
            if low.starts_with("ld.w") {
                assert!(!result.status.success() && err.contains("PCALA_LO12"), "{err}");
                continue;
            }
            assert!(result.status.success(), "{err}");
            let image = dir.path().join("out.so");
            let bytes = read_at_va(&image, 0x432000, 8);
            let hi = i32::from_le_bytes(bytes[..4].try_into().unwrap());
            let lo = i32::from_le_bytes(bytes[4..].try_into().unwrap());
            assert_eq!((hi << 7 >> 12, (lo << 6 >> 16) * 4), (-509, -2016));
            let rels = readelf_stdout(&["-Wr"], &image);
            assert!(rels.lines().any(|l| l.contains("R_LARCH_JUMP_SLOT") && l.contains(" bar ")), "{rels}");
            let gnu = link("ld.bfd");
            assert!(!gnu.status.success() && String::from_utf8_lossy(&gnu.stderr).contains("PCALA_HI20"));
        }
    }
}
