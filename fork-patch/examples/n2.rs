pub struct T { pub s: Vec<u8>, pub o: Vec<usize> }
impl T { pub fn order(&self) -> &Vec<usize> { &self.o } }
#[derive(Clone,Copy)] pub struct E<'t> { pub k: usize, pub m: std::marker::PhantomData<&'t u8> }
impl E<'_> { #[inline(never)] pub fn dup(self) -> bool { self.k > 7 } pub fn state(self, t: &T) -> u8 { t.s[self.k] } }
#[derive(Clone,Copy)] pub struct Q<'t> { pub e: E<'t>, pub up: bool }
pub struct S<'l> { pub a: Vec<&'l [u8]>, pub red: Vec<usize>, pub b: bool }
impl<'l> S<'l> {
  pub fn note(&mut self, o: &Vec<usize>, m: usize) { if o.len() == m { self.b = true; } else { self.red.push(m); } }
  pub fn ad(&mut self, t: &T, q: &Q<'_>, m: usize) -> bool { let o = t.order(); if q.e.dup() && (q.up || q.e.state(t) != 0) { self.note(o, m); } if q.up { return true; } self.b |= o.len() > m; self.b }
}
