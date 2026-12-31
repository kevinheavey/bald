unsafe extern "C" {
    fn bald_cpu_avx2() -> u8;
    fn bald_cpu_ssse3() -> u8;
    fn bald_cpu_avx512f() -> u8;
}

fn main() {
    let wide = u8::from(std::is_x86_feature_detected!("avx2"));
    let narrow = u8::from(std::is_x86_feature_detected!("ssse3"));
    let streaming = u8::from(std::is_x86_feature_detected!("avx512f"));
    for _ in 0..1025 {
        assert_eq!(unsafe { bald_cpu_avx2() }, wide);
        assert_eq!(unsafe { bald_cpu_ssse3() }, narrow);
        assert_eq!(unsafe { bald_cpu_avx512f() }, streaming);
        assert_eq!(u8::from(std::is_x86_feature_detected!("avx2")), wide);
        assert_eq!(u8::from(std::is_x86_feature_detected!("ssse3")), narrow);
        assert_eq!(u8::from(std::is_x86_feature_detected!("avx512f")), streaming);
    }
    println!("{wide} {narrow} {streaming}");
}
