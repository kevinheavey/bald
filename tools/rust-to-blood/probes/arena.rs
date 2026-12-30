use bald_input_storage::LinkStorage;
use std::cell::Cell;
fn n(a: &Cell<u64>, k: u32) -> u32 { a.set(a.get().wrapping_mul(131).wrapping_add(k as u64)); k }
#[derive(Clone, Copy, Debug, PartialEq)] pub struct R { a: u32, b: u64 }
pub struct O { v: Vec<u32>, s: String }
#[derive(Clone, Copy)] pub struct L<'a> { r: &'a [u32], w: Option<&'a O> }
fn st() -> LinkStorage { LinkStorage::new() }
fn cp<'l>(s: &'l LinkStorage, x: &[u32]) -> &'l mut [u32] { s.copy_slice(x) }
fn mx<'l>(s: &'l LinkStorage, x: &[u32]) -> &'l [u32] { let r = cp(s, x); r[0] += 5; r }
fn er<'l>(s: &'l LinkStorage, x: &[u32]) -> Result<&'l [u32], String> { if x.len() > 2 { return Err("long".into()); } let r = s.slice(3, 1u32); if x.is_empty() { return Ok(&[]); } r[x.len()] = 7; Ok(r) }
pub fn c_1() -> String { let s = st(); let a = cp(&s, &[1, 2]); let b = cp(&s, a); a[0] = 9; b[1] = 8; format!("{a:?} {b:?}") }
pub fn c_2() -> String { let s = st(); let mut v = vec![1, 2]; let a = mx(&s, &v); v[0] = 7; let b = mx(&s, &v); format!("{a:?} {b:?} {v:?}") }
pub fn c_3() -> String { let s = st(); let g = Cell::new(0); let a = s.slice(n(&g, 2) as usize, n(&g, 3)); a[1] = n(&g, a[0]); format!("{a:?} {}", g.get()) }
pub fn c_4() -> String { let s = st(); let g = Cell::new(0); let a = s.with_arena(|x| x.slice_with(n(&g, 3) as usize, |i| n(&g, i as u32 * 2))); a.reverse(); format!("{a:?} {}", g.get()) }
pub fn c_5() -> String { let s = st(); format!("{:?} {:?} {:?}", er(&s, &[1]), er(&s, &[]), er(&s, &[1, 2, 3])) }
pub fn c_6() -> String { let s = st(); let a = s.slice(4, 0u32); let (x, y) = a.split_at_mut(2); x[1] = 5; y[0] = x[1] + 1; y.copy_from_slice(x); format!("{a:?}") }
pub fn c_7() -> String { let s = st(); let r = s.boxed_no_drop(R { a: 1, b: 2 }); let q = *r; r.a = 6; let z: &R = r; format!("{q:?} {z:?}") }
pub fn c_8() -> String { let s = st(); let mut o = O { v: vec![1], s: "x".into() }; o.v.push(3); let k = s.retain(o); let l = L { r: &k.v, w: Some(k) }; let m = L { r: &l.r[1..], ..l }; format!("{:?} {:?} {}", l.r, m.r, m.w.map_or("", |w| &w.s)) }
pub fn c_9() -> String { let s = st(); let a = s.slice(3, 0u32); for (i, x) in a.iter_mut().enumerate() { if i == 1 { continue; } *x = i as u32 + 4; } let c: &[u32] = a; let d = c; format!("{:?} {}", d, c.iter().sum::<u32>()) }
pub fn c_10() -> String { let s = st(); let a = s.slice(3, 1u32); a[3 + std::hint::black_box(0)] = 1; "no".into() }
pub fn c_11() -> String { let s = st(); let a: &mut [u32] = s.slice(3, 1u32); let _x = &mut a[std::hint::black_box(7)]; "no".into() }
pub fn c_12() -> String { let s = st(); let mut last: &[u32] = &[]; for i in 0..3u32 { let r = s.slice(2, i); r[0] = i * 2; last = r; } format!("{last:?}") }
pub fn c_13() -> String { let s = st(); let a = s.slice(5, 1u8); let b = s.slice_zeroed::<u8>(2); a[1..3].copy_from_slice(&[7, 8]); a[3..].copy_from_slice(b); b[0] = 9; a.sort_unstable(); format!("{a:?} {b:?}") }
pub fn c_14() -> String { let s = st(); let a = s.slice(2, R { a: 1, b: 1 }); let t = a; t[1].b += 3; let u = &mut t[0]; u.a = 4; let p = t[0]; t[0].a = 0; format!("{t:?} {p:?}") }
pub fn c_15() -> String { let s = st(); let a = s.with_arena(|x| { let r = x.copy_slice(&[3u32, 1, 2]); r.sort(); r }); let b = s.with_arena(|x| x.copy_slice(&a[1..])); b[0] = 0; format!("{a:?} {b:?}") }
pub fn c_16() -> String { let s = st(); let a = s.slice(2, 3u32); let f = |x: &mut [u32], k| { x[k] += 1; x[k] }; let y = f(a, 0) + f(a, 1); format!("{y} {a:?}") }
pub fn c_17() -> String { let s = st(); let (a, b) = (cp(&s, &[1]), cp(&s, &[2])); std::mem::swap(&mut a[0], &mut b[0]); let (a, b) = (b, a); a[0] += 10; format!("{a:?} {b:?}") }
pub fn c_18() -> String { let s = st(); let mut a = cp(&s, &[1]); let b = cp(&s, &[2]); let c = std::mem::replace(&mut a, b); c[0] = 5; a[0] = 6; format!("{a:?} {c:?}") }
pub fn c_19() -> String { let s = st(); let r = s.retain_copy_slice((0..4u32).map(|x| R { a: x, b: 1 }).collect()); let m = r.iter().filter(|x| x.a % 2 == 1).map(|x| x.b + x.a as u64).collect::<Vec<_>>(); let t = s.retain(m); format!("{:?} {:?}", t, r.last()) }
pub fn c_20() -> String { let s = st(); let c = if s.is_one_shot() { cp(&s, &[1]) } else { cp(&s, &[2, 3]) }; c[0] *= 2; format!("{c:?}") }
pub fn c_21() -> String { let s = st(); let a = s.aligned_copy(&[1, 2, 3]); let b = s.with_arena(|x| x.aligned_copy(&a[1..])); format!("{a:?} {b:?} {}", a[1..] == *b) }
pub fn c_22() -> String { let s = st(); let a = s.slice(2, 1u32); let a = &mut a[1..]; a[0] = 4; let r = s.retain_no_drop(&*a); format!("{:?}", r) }
