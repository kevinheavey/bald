# Items that are numbered and then skipped, in any order.
import random, sys
r = random.Random(int(sys.argv[1]))
o = ["use std::cell::Cell;","fn n(g: &Cell<u64>, k: i32) -> i32 { g.set(g.get().wrapping_mul(131).wrapping_add(k as u64)); k }"]
k = 0
B = ["v.iter().copied()","v.iter().map(|x| n(g, *x))","(1..5)","(1..=4).map(|x| n(g, x))","v.iter().rev().copied()","v[1..].iter().copied()","v.iter().copied().filter(|x| x % 2 == 0)","v.iter().copied().zip(w.iter().copied()).map(|p| p.0 * p.1)","\"abcde\".chars().map(|x| x as i32)","\"abc\".bytes().map(|x| x as i32)","v.chunks(2).map(|x| x[0])","v.windows(2).map(|x| x[0] - x[1])","v.iter().copied().chain([7, 8])","v.iter().flat_map(|x| 0..*x)","v.clone().into_iter()","v.iter().copied().skip(1)","v.iter().copied().take(3)"]
A = [".enumerate().skip(0)",".enumerate().skip(2)",".enumerate().skip(9)",".enumerate().skip(g.get() as usize + 1)",".enumerate().skip(1).skip(1)",".enumerate().skip(1).take(2)",".enumerate().take(3).skip(1)",".enumerate().skip(1).enumerate().map(|p| (p.0 + p.1.0, p.1.1))",".enumerate().skip(1).step_by(2)",".skip(1).enumerate().skip(1)",".enumerate().skip(1).filter(|p| p.0 != 2)",".enumerate().skip(1).rev()",".enumerate().rev().skip(1)",".enumerate().skip(1).peekable()"]
U = ["for (i, x) in Z { if x == 3 { continue; } t = t * 3 + x * 2 + i as i32; }","t = Z.map(|(i, x)| i as i32 * 5 + x).sum();","let y: Vec<_> = Z.collect(); t = y.len() as i32; if let Some(y) = y.first() { t += y.0 as i32 * 100; }","let mut z = Z; while let Some((i, x)) = z.next() { t = t * 3 + x + i as i32; }","t = Z.find(|p| p.1 > 2).map_or(77, |p| p.0 as i32);","t = Z.count() as i32;","t = Z.last().map_or(5, |p| p.0 as i32 + p.1);"]
for a, b, u in r.sample([(a, b, u) for a in A for b in B for u in U], 300):
    k += 1
    o.append(f"pub fn c_{k}() -> String {{ let g = &Cell::new(0); let v = vec![1, 2, 3, 4]; let w = vec![4, 5, 6]; let mut t: i32 = 0; {u.replace('Z',b+a,1)} format!(\"{{t}} {{}}\", g.get()) }}")
print("\n".join(o))
