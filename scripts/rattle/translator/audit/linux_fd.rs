// The Rust dialect can call both operations directly. Rattle's x86-64
// fstat contract takes exactly 144 bytes of initialized storage. The C
// control checks the size and these three field offsets against glibc.
use std::os::linux::{fcntl_getfl, fstat};

fn main() {
    let mut status = [0u8; 144];
    let flags = fcntl_getfl(0, 3);
    assert!(flags >= 0);
    assert_eq!(fstat(0, &mut status), 0);
    let device = u64::from_le_bytes(status[0..8].try_into().unwrap());
    let inode = u64::from_le_bytes(status[8..16].try_into().unwrap());
    let mode = u32::from_le_bytes(status[24..28].try_into().unwrap());
    println!("{} {} {} {}", flags, device, inode, mode);
    let bad = 2147483647;
    let flags_error = fcntl_getfl(bad, 3);
    let stat_error = fstat(bad, &mut status);
    println!("{} {}", flags_error, stat_error);
}
