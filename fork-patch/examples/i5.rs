pub fn sel(c: &mut Vec<usize>, a: &[&[u8]]) { c.push(a.len()) }
pub fn f<'l, M: Fn(usize) -> Option<(&'l [&'l [u8]], usize)>>(c: &mut Vec<usize>, m: &M, n: usize) -> usize { let mut i = 0; while i < n { if let Some((s, _)) = m(i) { sel(c, s); } i += 1; } c.len() }
