fn main() {
    let mut wide = 0usize;
    let mut narrow = 0usize;
    let mut streaming = 0usize;
    for _ in 0..1025 {
        if ::rt_cpu::detected!("avx2") {
            wide += 1;
        }
        if ::rt_cpu::detected!("ssse3") {
            narrow += 1;
        }
        if ::rt_cpu::detected!("avx512f") {
            streaming += 1;
        }
    }
    println!("{wide} {narrow} {streaming}");
}
