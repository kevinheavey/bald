pub struct P { pub s: Option<u32> }
pub fn f<'a>(v: Option<&'a Vec<P>>) -> impl Iterator<Item = u32> + 'a { v.into_iter().flatten().map(|p| p.s.unwrap_or(0)) }
