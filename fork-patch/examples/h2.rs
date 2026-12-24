pub struct C<'l> { pub n: Vec<&'l [u8]>, pub k: usize }
pub struct R<'s, 'l> { pub c: &'s mut C<'l> }
impl R<'_, '_> { pub fn record(&mut self, k: usize) { if k > 3 { self.c.k = k; } } }
