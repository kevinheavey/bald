use bald_elf_hash::{elf_hash, elf_hash_cstr, gnu_hash, gnu_hash_cstr};

fn sysv_reference(bytes: &[u8]) -> u32 {
    bytes.iter().fold(0, |hash, &byte| {
        let next = (hash << 4) + u32::from(byte);
        let high = next & 0xf000_0000;
        (next ^ (high >> 24)) & !high
    })
}

fn gnu_reference(bytes: &[u8]) -> u32 {
    bytes.iter().fold(5381u32, |hash, &byte| hash.wrapping_mul(33).wrapping_add(u32::from(byte)))
}

fn check(bytes: &mut [u8], length: usize) {
    bytes[length] = 0;
    let name = &bytes[..length];
    let terminated = &bytes[..=length];
    let sysv = sysv_reference(name);
    let gnu = gnu_reference(name);
    assert_eq!(elf_hash(name), sysv, "{name:?}");
    assert_eq!(elf_hash_cstr(terminated), sysv, "{name:?}");
    assert_eq!(gnu_hash(name), gnu, "{name:?}");
    assert_eq!(gnu_hash_cstr(terminated), gnu, "{name:?}");
}

#[test]
fn tst_dl_hash() {
    // glibc elf/tst-dl-hash checks all lengths 0 through 99 with repeated
    // bytes and randomized non-NUL input. Use a reproducible byte stream.
    let mut state = 0x1234_5678u32;
    let mut bytes = [0; 100];
    for length in 0..100 {
        for _ in 0..100 {
            for byte in &mut bytes[..length] {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                *byte = ((state >> 24) as u8).max(1);
            }
            check(&mut bytes, length);
        }
        for pattern in [0xff, 1, 0x80, 0x88] {
            bytes[..length].fill(pattern);
            check(&mut bytes, length);
        }
    }
}
