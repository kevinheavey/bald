//! `--build-id=fast` tells programs apart that differ in one byte.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::{have, skip_unless};
use std::process::Command;

/// The first 8 bytes of the hash once lost what only reached one of its
/// accumulators, as a byte in the last 128 of each MiB can.
#[test]
fn programs_with_other_exit_statuses_have_other_fast_ids() {
    skip_unless!(elf_x86_64_host() && have(&["clang"]));
    let t = AsmLinks::new();
    // The name of the note's owner, then the ID.
    let note = [&8u32.to_le_bytes()[..], &3u32.to_le_bytes(), b"GNU\0"].concat();
    for flavor in ["ld.bfd", "ld.lld"] {
        let bald = t.bald(flavor);
        let link = |place: usize, status: u8| {
            let object = t.obj(
                "status",
                &format!(
                    ".globl _start\n_start: mov $60,%eax\nmovzbl status(%rip),%edi\nsyscall\n\
                     .data\n.ascii \"table of zeros\"\n.zero {place}\nstatus: .byte {status}\n.zero {}\n",
                    (2 << 20) - place
                ),
            );
            let image = t.link_to_ok(&bald, "out", &["--build-id=fast", &object], false);
            let at = |bytes: &[u8]| image.windows(bytes.len()).position(|window| window == bytes).unwrap();
            let id = at(&note) + note.len();
            (image[id..id + 8].to_vec(), at(b"table of zeros") + 14)
        };
        let table = link(0, 0).1;
        for byte in (0..128).step_by(4) {
            let place = (1 << 20) - 128 + byte - table;
            let ids = [11, 29].map(|status| {
                let (id, at) = link(place, status);
                assert_eq!(at, table, "{flavor}");
                assert_eq!(Command::new(t.path("out")).status().unwrap().code(), Some(i32::from(status)));
                id
            });
            assert_ne!(ids[0], ids[1], "{flavor}: byte {byte} of the last block");
        }
    }
}
