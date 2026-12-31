fn main() {
    let source = [21u16, 23, 0, 33, 9, 7, 57, 18, 19];
    for n in 0..=8usize {
        let s = &source[1..1 + n];
        let (p, len) = span_args::parts(s);
        assert!(p == s.as_ptr());
        assert_eq!(len, n);
        let mut dst = [82u16; 10];
        assert_eq!(span_args::copy(s, &mut dst[1..]), n);
        assert_eq!(dst[0], 82);
        assert_eq!(dst[n + 1], 82);
        for i in 0..n {
            assert_eq!(dst[i + 1], source[i + 1]);
        }
    }
    let mut many = [(); 32768];
    assert_eq!(span_args::copy(&[(); 32768], &mut many), 32768);
    println!("raw slice calls");
}
