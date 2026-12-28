#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr};

#[test]
fn arm_target2_keeps_the_input_section_as_the_got_target() {
    let Some(t) = TestDir::with_tools(&["clang", "llvm-nm", "llvm-readelf"]) else {
        return;
    };
    let assemble = |name, source| clang_object(&t.path(name), source, &["--target=armv7-linux-gnueabi"]);
    let first = assemble("first.s", ".data\n.word 37\n");
    let second =
        assemble("second.s", ".data\n.word 83\n.text\n.globl _start\n_start: .word .data(target2)\n.word .data\n");
    let (part, again, image) = (t.path("part"), t.path("again"), t.path("image"));
    for flavor in ["ld.bfd", "ld.lld"] {
        // TARGET2's interpretation belongs to the final link. Only the ABS32
        // beside it can take the input section's offset in its addend.
        bald_ok(&part, &["-flavor", flavor, "-r", "--target2=abs"], &[&first, &second]);
        bald_ok(&again, &["-flavor", flavor, "-r", "-x"], &[&part]);
        bald_ok(&image, &["-flavor", flavor, "--target2=got-rel"], &[&again]);
        let word = |at| u32::from_le_bytes(read_at_va(&image, at, 4).try_into().unwrap());
        let place = sym_addr(&image, "_start");
        let slot = (place as u32).wrapping_add(word(place));
        let target = word(u64::from(slot));
        assert_eq!(target, word(place + 4), "{flavor}");
        assert_eq!(word(u64::from(target)), 83, "{flavor}");
    }
}
