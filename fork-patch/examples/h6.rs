pub struct C<'l> { pub n: Vec<&'l [u8]>, pub w: Vec<usize>, pub k: usize }
impl<'l> C<'l> { pub fn claim(&mut self, _o: &u8, k: usize) { self.k = k; } }
pub trait Record<A, B> { fn record(&self, a: &mut A, b: &mut B, k: usize, dup: bool); }
pub struct R<'s> { pub o: &'s u8, pub m: usize }
impl<'l> Record<C<'l>, Vec<usize>> for R<'_> {
    fn record(&self, c: &mut C<'l>, d: &mut Vec<usize>, k: usize, dup: bool) {
        if k > 3 { c.claim(self.o, k); }
        d.push(k);
        if dup { c.w.push(self.m); }
    }
}
pub fn raise<A, B, X: Record<A, B>>(rows: &[(usize, bool)], r: &X, a: &mut A, b: &mut B) -> Result<(), u8> {
    for &(k, dup) in rows { if k == 9 { return Err(1); } if k > 1 { r.record(a, b, k, dup); } }
    Ok(())
}
pub fn step<'l>(c: &mut C<'l>, rows: &[(usize, bool)], rec: Option<(&mut Vec<usize>, Option<&u8>)>, m: usize) -> Result<Option<usize>, u8> {
    let listed = rec.as_ref().and_then(|(_, l)| l.as_ref());
    if listed.is_some() { c.k = 5; }
    if let Some((d, _)) = rec {
        let o = 3u8;
        let r = R { o: &o, m };
        raise(rows, &r, c, d)?;
    } else { c.k = 0; }
    c.w.push(m);
    Ok(Some(m))
}
