use bald_elf_replace_reloc::{Context, Target, apply};

const _: () = assert!(usize::BITS == 64);

fn main() {
    let ctx = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
    for kind in [1, 2, 4, 10, 11, 24] {
        for len in [6, 7, 10, 11, 12] {
            for (base, offset, address, addend) in [
                (0, 3, 0x123456, -4),
                (u64::MAX, 3, 0, -1),
                (0, 0, 1 << 31, 0),
                (0, 0, 1 << 31, -1),
                (1 << 31, 0, 0, -1),
                (1 << 31, 0, 0, 0),
                (0, 3, 1 << 32, 0),
                (0, 3, 1 << 32, -1),
                (1, 3, 0x8877665544332211, i64::MAX),
                (0, 3, u64::MAX, i64::MIN),
                (0, u64::MAX, 0, 0),
            ] {
                let mut section = [0xa5; 12];
                let target = Target { address, ..Default::default() };
                let result = apply(&mut section[..len], base, true, (kind, offset, addend), &target, &ctx);
                assert!(!matches!(result, Ok(Some(_))));
                println!("{} {:?}", result.is_ok(), section);
            }
        }
    }
}
