pub fn sel(c: &mut Vec<usize>, a: &[&[u8]], _e: &[Option<&u8>]) { c.push(a.len()) }
pub fn f<'a, 'l>(c: &mut Vec<usize>, m: Option<(&'l [&'l [u8]], &'a [Option<&'l u8>])>) -> usize { if let Some((s, e)) = m { sel(c, s, e); } c.len() }
