pub fn src(l: &u8, c: &[u8]) -> Option<u8> { if *l > 0 { c.first().copied() } else { None } }
pub enum W { F(usize), G }
pub fn f<'l>(causes: &mut Vec<(&'l [u8], W)>, l: &u8, n: usize, out: &mut Vec<u8>) {
    let mut i = 0;
    while i < n {
        let v = causes.get(i).and_then(|c| src(l, c.0)).unwrap_or_else(|| 0);
        out.push(v); i += 1;
    }
}
