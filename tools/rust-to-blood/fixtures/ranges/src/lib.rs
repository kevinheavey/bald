//! Bounds are checked where Rust checks them, and a condition comes before the value.

pub fn add(totals: &mut [u32], counts: &[u32]) {
    let totals = &mut totals[..counts.len()];
    for i in 0..counts.len() {
        totals[i] += counts[i];
    }
}
pub fn late(xs: &mut [u32], n: usize, log: &mut Vec<u8>) {
    let ys = &mut xs[1..n];
    log.push(1);
    if n > 9 {
        ys[0] = 1;
    }
}
pub fn checked(v: Vec<u8>, n: usize) -> Option<(Vec<u8>, usize)> {
    (n <= v.len()).then_some((v, n))
}
pub fn down(a: u8, b: u8) -> Vec<u8> {
    let mut v = vec![];
    for x in (a..=b).rev() {
        v.push(x);
    }
    v
}
pub fn down_signed(a: i8, b: i8) -> usize {
    let mut v = 0;
    for _ in (a..=b).rev() {
        v += 1;
    }
    v
}
#[test]
fn adds() {
    let mut t = [1, 2, 3];
    add(&mut t, &[5, 6]);
    assert_eq!(t, [6, 8, 3]);
    add(&mut t, &[]);
    assert_eq!(t, [6, 8, 3]);
}
#[test]
#[should_panic]
fn too_many() {
    add(&mut [1], &[5, 6]);
}
#[test]
#[should_panic(expected = "out of range")]
fn early() {
    late(&mut [1, 2], 5, &mut Vec::new());
}
#[test]
fn some() {
    assert_eq!(checked(vec![1, 2], 2), Some((vec![1, 2], 2)));
    assert!(checked(vec![1], 2).is_none());
}
#[test]
fn reversed() {
    assert_eq!(down(0, 2), [2, 1, 0]);
    assert_eq!(down(3, 3), [3]);
    assert_eq!(down(4, 3), []);
    assert_eq!(down(0, 255).len(), 256);
    assert_eq!(down_signed(-128, 127), 256);
}
#[test]
fn hex() {
    assert_eq!(format!("{:x?} {:X?} {:#x?}", 255u8, 171u32, -1i8), "ff AB 0xff");
}
