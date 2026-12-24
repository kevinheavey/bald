pub struct G<'l> { pub v: Vec<&'l [u8]> }
impl<'l> G<'l> { pub fn ext(&mut self, _k: usize) { } }
pub struct C<'l> { pub g: G<'l>, pub k: usize }
pub fn f<'l>(c: &mut C<'l>, b: bool) -> usize { if b { c.g.ext(1); } c.k }
