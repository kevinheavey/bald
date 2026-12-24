pub struct G<'l> { pub v: Vec<&'l [u8]> }
impl<'l> G<'l> { pub fn ext(&mut self, _k: usize) { } }
pub struct C<'l> { pub g: G<'l>, pub k: usize }
pub fn f<'l>(c: &mut C<'l>, n: usize) -> usize { let mut i = 0; while i < n { if i > 3 { c.g.ext(1); } i += 1; } c.k }
