#[kani::proof]
fn least_sufficient_bucket() {
    let n: usize = kani::any();
    kani::assume(n > 0 && n <= super::MAGAZINE_LIMIT);
    let class = super::class_of(n);
    assert!(class > 0 && class < super::NCLASS);
    let size = super::bucket_size(class);
    assert!(super::bucket_size(class - 1) < n && n <= size && size <= super::MAGAZINE_LIMIT);
    assert_eq!(super::class_of(size), class);
    kani::cover!(n == 2049 && size == 4096, "first power-of-two class");
    kani::cover!(n == super::MAGAZINE_LIMIT, "last byte in final bucket");
}
