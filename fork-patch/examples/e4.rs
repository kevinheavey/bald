pub enum W { F(usize), G }
pub fn f<'l>(causes: &mut Vec<(&'l [u8], W)>, vs: Option<&[u8]>, n: usize, out: &mut Vec<u8>) {
    let mut i = 0;
    while i < n {
        let v = causes.get(i).map(|_| 1).unwrap_or_else(|| match (causes.get(i), vs) { (Some(&(_, W::F(j))), Some(vs)) => vs[j], _ => 0 });
        out.push(v); i += 1;
    }
}
