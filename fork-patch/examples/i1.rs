pub struct G<'l> { pub v: Vec<&'l [u8]> }
impl<'l> G<'l> { pub fn ext(&mut self, s: &[&'l [u8]]) { if let Some(x) = s.first() { self.v.push(x); } } }
pub struct C<'l> { pub g: G<'l>, pub k: usize }
pub fn f<'l>(c: &mut C<'l>, m: Option<&'l [&'l [u8]]>) -> usize { if let Some(s) = m { c.g.ext(s); } c.k }
