pub fn src(c: &[u8]) -> usize { c.len() }
pub fn f<'l>(causes: &[(&'l [u8], u32)], b: bool) -> usize {
    let x = match causes.get(0) { Some(c) => src(c.0), None => 0 };
    if b { x } else { 1 }
}
