pub struct C<'l> { pub n: Vec<&'l [u8]>, pub k: usize }
impl C<'_> { pub fn done(&self) -> bool { self.k > 9 } }
pub struct S<'s, 'l> { pub q: &'s mut Vec<usize>, pub c: &'s mut C<'l>, pub r: &'s [&'l [u8]], pub o: Option<&'s Vec<&'l [u8]>> }
pub fn step(c: &mut C<'_>, q: &mut Vec<usize>, i: usize) { c.k = i; q.push(i); }
pub fn a(s: &mut S<'_, '_>) { step(s.c, s.q, 1); }
pub fn b(s: &mut S<'_, '_>) { let S { q, c, .. } = s; step(c, q, 1); }
pub fn d(s: &mut S<'_, '_>, h: &mut usize) { let S { q, c, .. } = s; while *h < q.len() { step(c, q, *h); *h += 1; } }
pub fn e(s: &mut S<'_, '_>, h: &mut usize) { let S { q, c, .. } = s; while *h < q.len() && !c.done() { step(c, q, *h); *h += 1; } }
pub fn f<'s, 'l>(s: &mut S<'s, 'l>, h: &mut usize) { if s.c.done() { return g(s, h); } b(s) }
pub fn g<'s, 'l>(s: &mut S<'s, 'l>, h: &mut usize) { s.c.k = *h; *h = 0; }
