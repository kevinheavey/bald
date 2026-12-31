//! Reference adjustments and slice identity, for Rust and generated Rattle tests.
use core::ptr::eq as same;
fn tap<'a>(log: &mut u32, n: u32, x: &'a [u32]) -> &'a [u32] {
    *log = *log * 10 + n;
    x
}
fn thin(a: *const u32, b: *const u32) -> bool {
    same(a, b)
}
#[test]
fn identity() {
    let a = [7u32, 7];
    let b = [7u32, 7];
    let z = [(); 3];
    let mut log = 0;
    assert!(thin(&a[0], &a[0]), "pointer check");
    assert!(!thin(&a[0], &b[0]), "pointer check");
    assert!(same(tap(&mut log, 1, &a[..]), tap(&mut log, 2, &a[..])), "pointer check");
    assert_eq!(log, 12);
    assert!(!same(&a[..], &b[..]), "pointer check");
    assert!(!same(&a[..0], &a[1..1]), "pointer check");
    assert!(same(&a[..0], &a[..0]), "pointer check");
    assert!(!same(&z[..], &z[..2]), "pointer check");
    assert!(same(&z[..1], &z[1..2]), "pointer check");
    assert!(same::<[u32]>(&a[..], &a[..]), "pointer check");
}

use core::ptr::NonNull as Pointer;

#[inline(never)]
pub fn start<T>(part: &[T]) -> Pointer<T> {
    Pointer::from(part).cast()
}

#[inline(never)]
pub fn erase(part: &[u32]) -> Pointer<u8> {
    Pointer::from(part).cast::<u8>()
}

#[test]
fn data_pointer() {
    let a = [17u32, 6, 27, 12];
    for offset in 0..=a.len() {
        for end in offset..=a.len() {
            let s = &a[offset..end];
            assert!(start(s).as_ptr() == s.as_ptr().cast_mut(), "same element pointer");
            assert!(erase(s).as_ptr() == s.as_ptr().cast_mut().cast(), "same byte pointer");
        }
    }
    let z = [(); 4];
    for offset in 0..=z.len() {
        let part = &z[offset..];
        assert!(start(part).as_ptr() == part.as_ptr().cast_mut(), "ZST pointer");
    }
}
