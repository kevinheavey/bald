fn say(t: &mut Vec<i64>, x: i64) -> i64 { t.push(x); x }
fn bump(n: &mut i64) -> i64 { *n += 1; *n }
fn at(n: &mut usize) -> usize { *n += 1; *n - 1 }
fn three(a: i64, b: i64, c: i64) -> i64 { a * 100 + b * 10 + c }
#[derive(Debug, Clone, Copy, PartialEq)]
struct P { a: i64, b: i64, c: i64 }
struct W { v: Vec<i64>, n: usize }
impl W { fn step(&mut self) -> usize { self.n += 1; self.n - 1 } fn add(&mut self, x: i64) -> i64 { self.v.push(x); self.v.len() as i64 } }
fn shown(v: &[i64]) -> String { let mut s = String::new(); for x in v { s.push_str(&x.to_string()); s.push(' '); } s }
pub fn c_args() -> String { let mut n = 0; three(bump(&mut n), bump(&mut n), bump(&mut n)).to_string() }
pub fn c_args_read() -> String { let mut n = 1; three(n, bump(&mut n), n).to_string() }
pub fn c_args_block() -> String { let mut n = 1; three(n, { n = 5; n }, n).to_string() }
pub fn c_struct() -> String { let mut n = 0; let p = P { c: bump(&mut n), a: bump(&mut n), b: bump(&mut n) }; format!("{p:?}") }
pub fn c_struct_read() -> String { let mut n = 0; let p = P { c: n, a: bump(&mut n), b: n }; format!("{p:?}") }
pub fn c_struct_base() -> String { let mut n = 0; let q = P { a: 7, b: 8, c: 9 }; let p = P { b: bump(&mut n), ..P { a: bump(&mut n), ..q } }; format!("{p:?}") }
pub fn c_tuple() -> String { let mut n = 0; let p = (n, bump(&mut n), n, bump(&mut n)); format!("{p:?}") }
pub fn c_array() -> String { let mut n = 0; let p = [n, bump(&mut n), n, bump(&mut n)]; format!("{p:?}") }
pub fn c_vec() -> String { let mut n = 0; let p = vec![n, bump(&mut n), n, bump(&mut n)]; format!("{p:?}") }
pub fn c_binary() -> String { let mut n = 1; (n * 10 + bump(&mut n) * n).to_string() }
pub fn c_binary2() -> String { let mut n = 1; let r = n + { n = 10; n } + n; r.to_string() }
pub fn c_compare() -> String { let mut n = 1; (n < bump(&mut n) && n == 2).to_string() }
pub fn c_assign_index() -> String { let mut v = vec![0i64; 4]; let mut i = 0; v[at(&mut i)] = i as i64 + 5; format!("{v:?} {i}") }
pub fn c_assign_index2() -> String { let mut v = vec![0i64; 4]; let mut i = 0; v[i] = { i = 2; 9 }; format!("{v:?} {i}") }
pub fn c_assign_index3() -> String { let mut v = [0i64; 4]; let mut i = 0; v[i] = { i += 2; 9 }; format!("{v:?} {i}") }
pub fn c_compound_index() -> String { let mut v = vec![1i64; 4]; let mut i = 0; v[at(&mut i)] += i as i64 * 10; format!("{v:?} {i}") }
pub fn c_compound_index2() -> String { let mut v = vec![1i64, 2, 3, 4]; let mut i = 0; v[i] += { i = 2; 9 }; format!("{v:?} {i}") }
pub fn c_compound_self() -> String { let mut n = 5; n += { n = 100; 1 }; n.to_string() }
pub fn c_compound_self2() -> String { let mut n = 5; n -= bump(&mut n); n.to_string() }
pub fn c_compound_wrap() -> String { let mut w = std::num::Wrapping(5u8); let mut k = 0; w += { k += 1; std::num::Wrapping(255) }; format!("{} {k}", w.0) }
pub fn c_method() -> String { let mut w = W { v: vec![], n: 0 }; let i = w.step(); let r = w.add(i as i64) + w.add(3) * w.add(4); format!("{r} {:?}", w.v) }
pub fn c_method_arg() -> String { let mut v = vec![1i64, 2]; v.push(v.len() as i64); let l = v.len(); v.insert(v.len() - 1, l as i64); format!("{v:?}") }
pub fn c_index_nested() -> String { let v = vec![2usize, 0, 1]; let mut i = 0; let r = v[v[at(&mut i)]] * 10 + v[at(&mut i)]; format!("{r} {i}") }
pub fn c_index_two() -> String { let mut m = vec![vec![0i64; 3]; 3]; let mut i = 0; m[at(&mut i)][at(&mut i)] = at(&mut i) as i64; format!("{m:?} {i}") }
pub fn c_field_assign() -> String { let mut p = P { a: 1, b: 2, c: 3 }; p.a = { p.b = 9; p.b + p.c }; format!("{p:?}") }
pub fn c_field_swap() -> String { let mut p = P { a: 1, b: 2, c: 3 }; (p.a, p.b) = (p.b, p.a); format!("{p:?}") }
pub fn c_destructure() -> String { let mut v = [1, 2, 3]; let mut i = 0; (i, v[i]) = (2, 7); format!("{v:?} {i}") }
pub fn c_destructure2() -> String { let (mut a, mut b) = (1, 2); (a, b) = (b, a + b); [a, b] = [b * 2, a]; format!("{a} {b}") }
pub fn c_short() -> String { let mut t = vec![]; let r = say(&mut t, 1) > 1 && say(&mut t, 2) > 0 || say(&mut t, 3) > 0; format!("{r} {}", shown(&t)) }
pub fn c_eager() -> String { let mut t = vec![]; let r = (say(&mut t, 1) > 1) & (say(&mut t, 2) > 0) | (say(&mut t, 3) > 0); format!("{r} {}", shown(&t)) }
pub fn c_minmax() -> String { let mut t = vec![]; let r = say(&mut t, 1).max(say(&mut t, 5)).min(say(&mut t, 3)); format!("{r} {}", shown(&t)) }
pub fn c_unwrap_or() -> String { let mut t = vec![]; let r = Some(say(&mut t, 1)).unwrap_or(say(&mut t, 2)); format!("{r} {}", shown(&t)) }
pub fn c_unwrap_or_else() -> String { let mut t = vec![]; let r = Some(say(&mut t, 1)).unwrap_or_else(|| 2) + None.unwrap_or_else(|| say(&mut t, 3)); format!("{r} {}", shown(&t)) }
pub fn c_and() -> String { let mut t = vec![]; let r: Option<i64> = None::<i64>.and(Some(say(&mut t, 2))); format!("{r:?} {}", shown(&t)) }
pub fn c_or() -> String { let mut t = vec![]; let r: Option<i64> = Some(1).or(Some(say(&mut t, 2))); format!("{r:?} {}", shown(&t)) }
pub fn c_then_some() -> String { let mut t = vec![]; let r = (t.len() > 3).then_some(say(&mut t, 2)); format!("{r:?} {}", shown(&t)) }
pub fn c_map_or() -> String { let mut t = vec![]; let r = Some(4).map_or(say(&mut t, 2), |x| x + 1); format!("{r:?} {}", shown(&t)) }
pub fn c_ok_or() -> String { let mut t = vec![]; let r: Result<i64, i64> = Some(4).ok_or(say(&mut t, 2)); format!("{r:?} {}", shown(&t)) }
pub fn c_range_loop() -> String { let mut n = 3; let mut k = 0; for i in 0..n { n += 1; k += i; } format!("{n} {k}") }
pub fn c_range_loop2() -> String { let mut v = vec![1, 2, 3]; for i in 0..v.len() { let x = v[i]; v.push(x * 2); } format!("{v:?}") }
pub fn c_range_start() -> String { let mut a = 1; let mut k = vec![]; for i in a..=a + 2 { a = 9; k.push(i); } format!("{k:?} {a}") }
pub fn c_range_rev() -> String { let mut n = 4; let mut k = vec![]; for i in (0..n).rev() { n = 0; k.push(i); } format!("{k:?} {n}") }
pub fn c_range_step() -> String { let mut n = 2; let mut k = vec![]; for i in (0..9).step_by(n) { n = 5; k.push(i); } format!("{k:?} {n}") }
pub fn c_range_var() -> String { let mut k = vec![]; for mut i in 0..4 { i *= 2; k.push(i); i += 1; let _ = i; } format!("{k:?}") }
pub fn c_range_full() -> String { let mut c = 0u32; for i in 250u8..=255 { c += i as u32; } c.to_string() }
pub fn c_range_empty() -> String { let mut c = 0; for i in 5..2 { c += i; } for i in 5..=4 { c += i; } c.to_string() }
pub fn c_range_i8() -> String { let mut c = 0i32; for i in -128i8..=127 { c += i as i32; } c.to_string() }
pub fn c_while_update() -> String { let mut i = 0; let mut k = vec![]; while { i += 1; i < 5 } { if i == 2 { continue; } k.push(i); } format!("{k:?} {i}") }
pub fn c_slice_after() -> String { let mut v = vec![1, 2, 3, 4]; let mut hi = 2; let s: i32 = v[..hi].iter().sum::<i32>() + { hi = 4; v[..hi].iter().sum::<i32>() }; v[0] = s; format!("{v:?}") }
pub fn c_closure_state() -> String { let mut n = 0; let mut f = |x: i64| { n += x; n }; let r = f(1) * 100 + f(2) * 10 + f(3); format!("{r} {n}") }
pub fn c_closure_copy() -> String { let mut n = 1; let mut f = move || { n += 1; n }; let r = f() * 10 + f(); format!("{r} {n}") }
pub fn c_let_copy() -> String { let mut p = P { a: 1, b: 2, c: 3 }; let q = p; p.a = 9; let r = &p; format!("{q:?} {r:?}") }
pub fn c_array_copy() -> String { let mut p = [1, 2, 3]; let q = p; p[0] = 9; let mut r = p; r[1] = 8; format!("{p:?} {q:?} {r:?}") }
pub fn c_array_pass() -> String { fn f(mut a: [i32; 3]) -> i32 { a[0] += 5; a[0] } let p = [1, 2, 3]; let r = f(p); format!("{p:?} {r}") }
pub fn c_struct_pass() -> String { fn f(mut a: P) -> i64 { a.a += 5; a.a } let p = P { a: 1, b: 2, c: 3 }; let r = f(p); format!("{p:?} {r}") }
pub fn c_replace() -> String { let mut p = P { a: 1, b: 2, c: 3 }; let o = std::mem::replace(&mut p.a, p.b * 10); format!("{p:?} {o}") }
pub fn c_vec_swap() -> String { let mut v = vec![1, 2, 3]; let mut w = vec![4]; std::mem::swap(&mut v, &mut w); w.push(5); format!("{v:?} {w:?}") }
pub fn c_format_order() -> String { let mut n = 0; format!("{1} {0} {1}", bump(&mut n), bump(&mut n)) }
pub fn c_return_mid() -> String { fn f(t: &mut Vec<i64>) -> i64 { let _x = say(t, 1) + if t.len() == 1 { return say(t, 7) } else { 0 } + say(t, 2); 0 } let mut t = vec![]; let r = f(&mut t); format!("{r} {}", shown(&t)) }
pub fn c_break_mid() -> String { let mut t = vec![]; let r = loop { let _a = three(say(&mut t, 1), if t.len() > 3 { break t.len() } else { 0 }, say(&mut t, 2)); }; format!("{r} {}", shown(&t)) }
pub fn c_question_mid() -> String { fn g(t: &mut Vec<i64>, x: i64) -> Option<i64> { t.push(x); (x < 3).then_some(x) } fn f(t: &mut Vec<i64>) -> Option<i64> { Some(three(g(t, 1)?, g(t, 3)?, g(t, 2)?)) } let mut t = vec![]; let r = f(&mut t); format!("{r:?} {}", shown(&t)) }
pub fn c_match_arm_order() -> String { let mut t = vec![]; let r = match 5 { x if say(&mut t, x) > 9 => 1, 5 if say(&mut t, 2) == 2 => 2, _ => 3 }; format!("{r} {}", shown(&t)) }
pub fn c_deref_assign() -> String { let mut a = 1; let r = &mut a; *r += { 5 }; *r = *r * *r; format!("{a}") }
pub fn c_oob_after_effect() -> String { let v = vec![1, 2]; let mut i = 5; let _ = v[at(&mut i)]; "no".into() }
pub fn c_div_order() -> String { let mut n = 0i64; let r = 10 / bump(&mut n) % 7; format!("{r}") }
pub fn c_wild_array() -> String { let v = [1, 2]; let mut i = 5; let _ = v[at(&mut i)]; "no".into() }
pub fn c_wild_slice() -> String { let v = vec![1, 2]; let _ = &v[1..9]; "no".into() }
pub fn c_wild_ok() -> String { let v = vec![1, 2]; let mut i = 0; let _ = v[at(&mut i)]; let _ = v[at(&mut i)]; i.to_string() }
pub fn c_wild_text() -> String { let v = vec!["a".to_string()]; let mut i = 1; let _ = &v[at(&mut i)]; i.to_string() }
pub fn c_wild_field() -> String { let v = vec![P { a: 1, b: 2, c: 3 }]; let mut i = 1; let _ = v[at(&mut i)].a; i.to_string() }
pub fn c_max_two() -> String { let mut n = 0; let r = bump(&mut n).max(bump(&mut n)); format!("{r} {n}") }
pub fn c_clamp() -> String { let mut n = 0; let r = bump(&mut n).clamp(bump(&mut n), bump(&mut n)); format!("{r} {n}") }
pub fn c_checked() -> String { let mut n = 0; let r = (bump(&mut n) as i32).checked_sub(bump(&mut n) as i32); format!("{r:?} {n}") }
pub fn c_pow() -> String { let mut n = 1; let r = bump(&mut n).pow(bump(&mut n) as u32); format!("{r} {n}") }
pub fn c_rotate() -> String { let mut n = 1; let r = (bump(&mut n) as u8).rotate_left(bump(&mut n) as u32); format!("{r} {n}") }
pub fn c_abs_diff() -> String { let mut n = 1; let r = bump(&mut n).abs_diff(bump(&mut n) * 5); format!("{r} {n}") }
pub fn c_rem_euclid() -> String { let mut n = -10; let r = bump(&mut n).rem_euclid(bump(&mut n)); format!("{r} {n}") }
pub fn c_signum() -> String { let mut n = 0; let r = bump(&mut n).signum(); format!("{r} {n}") }
pub fn c_abs() -> String { let mut n = -5; let r = bump(&mut n).abs(); format!("{r} {n}") }
pub fn c_div_ceil() -> String { let mut n = 6; let r = (bump(&mut n) as u64).div_ceil(bump(&mut n) as u64 - 6); format!("{r} {n}") }
pub fn c_wide() -> String { let mut n = 6; let r = bump(&mut n) as i128 * bump(&mut n) as i128 - bump(&mut n) as i128; format!("{r} {n}") }
pub fn c_overflowing() -> String { let mut n = 250; let r = (bump(&mut n) as u8).overflowing_add(bump(&mut n) as u8); format!("{r:?} {n}") }
pub fn c_get() -> String { let v = [5, 6, 7]; let mut i = 0; let r = v.get(at(&mut i)).copied(); let q = v.get(at(&mut i)..).map(|s| s.len()); format!("{r:?} {q:?} {i}") }
pub fn c_slice_ends() -> String { let v = [5, 6, 7, 8]; let mut i = 0; let r = &v[at(&mut i)..at(&mut i) + 2]; format!("{r:?} {i}") }
pub fn c_slice_ends_text() -> String { let v = "abcdef"; let mut i = 0; let r = &v[at(&mut i)..at(&mut i) + 2]; format!("{r:?} {i}") }
pub fn c_swap() -> String { let mut v = [5, 6, 7, 8]; let mut i = 0; v.swap(at(&mut i), at(&mut i) + 2); format!("{v:?} {i}") }
pub fn c_insert() -> String { let mut v = vec![5, 6, 7, 8]; let mut i = 1; v.insert(at(&mut i), i); format!("{v:?} {i}") }
pub fn c_copy_within() -> String { let mut v = [5, 6, 7, 8]; let mut i = 1; v.copy_within(at(&mut i)..4, i - 2); format!("{v:?} {i}") }
pub fn c_split_at() -> String { let v = [5, 6, 7, 8]; let mut i = 1; let (a, b) = v.split_at(at(&mut i)); format!("{a:?} {b:?} {i}") }
pub fn c_map_insert() -> String { let mut m = std::collections::BTreeMap::new(); let mut i = 1; m.insert(at(&mut i), at(&mut i)); m.insert(at(&mut i), i); format!("{m:?} {i}") }
pub fn c_assert_eq() -> String { let mut n = 0; assert_eq!(bump(&mut n) + 1, bump(&mut n)); assert!(bump(&mut n) == 3); n.to_string() }
pub fn c_repeat() -> String { let mut n = 0; let v = vec![bump(&mut n); bump(&mut n) as usize]; format!("{v:?} {n}") }
pub fn c_repeat_array() -> String { let mut n = 0; let v = [bump(&mut n); 3]; format!("{v:?} {n}") }
pub fn c_match_value() -> String { let mut n = 0; let r = match bump(&mut n) { 1 => 10, 2 => 20, _ => 30 }; let q = matches!(bump(&mut n), 2 | 3); format!("{r} {q} {n}") }
pub fn c_match_range() -> String { let mut n = 0; let r = match bump(&mut n) { ..=0 => 10, 1..5 => 20, _ => 30 }; format!("{r} {n}") }
pub fn c_if_let_value() -> String { let mut n = 0; if let 1 | 2 = bump(&mut n) { n += 10; } format!("{n}") }
pub fn c_cast_bool() -> String { let mut n = 0; let r = (bump(&mut n) == 1) as u8 + (bump(&mut n) == 1) as u8; format!("{r} {n}") }
pub fn c_format_width() -> String { let mut n = 0; format!("{:>1$}|{:.2$}", bump(&mut n), bump(&mut n) as usize * 3, bump(&mut n) as usize) }
pub fn c_format_block() -> String { let mut n = 0; format!("{} {} {:?}", bump(&mut n), { n += 5; n }, Some(bump(&mut n))) }
pub fn c_format_opt() -> String { let mut n = 0; format!("{} {:?} {:?}", bump(&mut n), Some(bump(&mut n)), if bump(&mut n) > 2 { "x" } else { "y" }) }
pub fn c_or_sub() -> String { let mut t = vec![]; let r = Some(say(&mut t, 1)).or(Some(say(&mut t, 2))); format!("{r:?} {}", shown(&t)) }
pub fn c_zip_opt() -> String { let mut t = vec![]; let r = Some(say(&mut t, 1)).zip(Some(say(&mut t, 2))); format!("{r:?} {}", shown(&t)) }
pub fn c_ok_or_sub() -> String { let mut t = vec![]; let r: Result<i64, i64> = Some(say(&mut t, 1)).ok_or(say(&mut t, 2)); format!("{r:?} {}", shown(&t)) }
pub fn c_map_or_sub() -> String { let mut t = vec![]; let r = Some(say(&mut t, 1)).map_or(say(&mut t, 2), |x| x + 1); format!("{r:?} {}", shown(&t)) }
pub fn c_opt_replace() -> String { let mut o = Some(1); let r = o.unwrap_or({ o = None; 5 }); format!("{r} {o:?}") }
pub fn c_opt_insert() -> String { let mut t = vec![]; let mut o = None; let r = o.replace(say(&mut t, 4)); let q = o.replace(say(&mut t, 5)); format!("{r:?} {q:?} {o:?} {}", shown(&t)) }
pub fn c_extend() -> String { let mut n = 0; let mut v = vec![1]; v.extend([bump(&mut n), bump(&mut n)]); v.extend_from_slice(&[bump(&mut n)]); format!("{v:?}") }
pub fn c_compare_slices() -> String { let mut n = 0; let r = [bump(&mut n), 5] < [bump(&mut n), 0]; let q = (bump(&mut n), 1) == (3, bump(&mut n)); format!("{r} {q} {n}") }
pub fn c_cmp() -> String { let mut n = 0; let r = bump(&mut n).cmp(&bump(&mut n)); format!("{r:?} {n}") }
pub fn c_sum_in_index() -> String { let mut n = 0; let v = [1, 2, 3, 4]; let r = v[at(&mut n)] + v[at(&mut n)] * v[at(&mut n)]; format!("{r} {n}") }
pub fn c_shl() -> String { let mut n = 0; let r = bump(&mut n) << bump(&mut n); let mut q = 1u32; q <<= bump(&mut n); format!("{r} {q} {n}") }
pub fn c_field_index() -> String { let mut w = W { v: vec![1, 2, 3], n: 0 }; let i = w.step(); w.v[i] += 5; let s = w.step(); w.v[s] = { w.n = 2; w.n as i64 }; format!("{:?} {}", w.v, w.n) }
pub fn c_compound_other() -> String { let mut p = P { a: 1, b: 2, c: 3 }; p.a += { p.a = 50; p.b }; p.b *= { p.b += 1; p.b }; format!("{p:?}") }
pub fn c_bool_compound() -> String { let mut n = 0; let mut b = true; b &= bump(&mut n) > 1; b |= bump(&mut n) > 1; b ^= bump(&mut n) == 3; format!("{b} {n}") }
