pub struct Q { pub n: Vec<usize> }
impl Q { pub fn selected(&mut self, _m: (usize, usize), _s: &[&[u8]], _t: &[usize]) { self.n.push(1); } }
pub struct C<'l> { pub n: Vec<&'l [u8]>, pub w: Vec<usize>, pub k: usize, pub q: Q }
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
pub fn raise<A, B, X: Record<A, B>>(rows: &[usize], r: &X, a: &mut A, b: &mut B) -> Result<(), u8> {
    for &k in rows { if k == 9 { return Err(1); } if k > 1 { r.record(a, b, k, true); } }
    Ok(())
}
pub fn step<'l, const L: bool>(c: &mut C<'l>, o: &u8, s: (&[&'l [u8]], &[usize]), rec: Option<&mut Vec<usize>>, lists: Option<(&[usize], &u8)>, m: usize) -> Result<Option<usize>, u8> {
    let refs = lists.map(|(_, r)| r);
    if !L {
        if let Some(d) = rec {
            let r = R { o, m };
            match lists {
                Some((x, _)) => { let _ = raise(x, &r, c, d); }
                None => raise(s.1, &r, c, d)?,
            }
        } else { c.k = 0; }
    }
    if !L { c.q.selected((m, c.k), s.0, s.1); }
    if refs.is_some() { c.w.push(m); }
    Ok(Some(m))
}
