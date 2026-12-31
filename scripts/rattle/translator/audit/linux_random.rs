fn main() {
    let mut bytes = [0u8; 17];
    for _ in 0..4 {
        let rc = std::os::linux::getrandom(&mut bytes, 0);
        println!("{}", rc);
    }
    let mut invalid = [0u8; 17];
    let rc = std::os::linux::getrandom(&mut invalid, 0x80000000u32);
    println!("{}", rc);
}
