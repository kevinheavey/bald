// This is a Rust dialect client of the stock Rattle Linux interface.
// Descriptor 1 is the captured output pipe. Linux cannot allocate i32::MAX as an fd.
fn main() {
    let good = std::os::linux::fcntl_getfd(1, 1);
    let bad = std::os::linux::fcntl_getfd(2147483647, 1);
    let mut b = [0u8; 1];
    let bad_read = std::os::linux::read(2147483647, &mut b);
    assert!(good >= 0);
    assert_eq!(bad, -9);
    assert_eq!(bad_read, -9);
    assert_eq!(b[0], 0);
    println!("fcntl {} {} read {}", good, bad, bad_read);
}
