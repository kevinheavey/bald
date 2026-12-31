fn main() {
    let mut count = 0u32;
    let mut checksum = 0u32;
    for x in 0..8192u32 {
        let v = x.wrapping_mul(3_452_432_713);
        let a = consumer::reversed(v);
        let b = consumer::untouched(v);
        assert!(a == v.swap_bytes() && b == v);
        assert!(consumer::check::<true>(v) && consumer::check::<false>(v));
        assert!(consumer::mapped::<true>(Some(v), Ok(v)) == (a,a,Some(a)));
        assert!(consumer::mapped::<false>(Some(v), Ok(v)) == (b,b,Some(b)));
        assert!(consumer::mapped::<true>(None,Err(31)) == (7,31,None));
        assert!(consumer::choose::<u32, true>(b, a) == a);
        assert!(consumer::choose::<u32, false>(b, a) == b);
        checksum = checksum.wrapping_add(a ^ b);
        count += 1;
    }
    println!("{} {}", count, checksum);
}
