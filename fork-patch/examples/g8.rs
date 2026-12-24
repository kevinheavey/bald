pub struct P { pub s: Option<u32> }
pub fn pre(p: &P, l: &u8) -> Option<u32> { if *l > 0 { p.s } else { None } }
pub fn f<'a, 'l: 'a>(l: &'a u8, (v, _w): (&'a [P], &'l [u8])) -> impl Iterator<Item = (usize, u32)> + 'a {
    v.iter().enumerate().flat_map(move |(i, p)| [p.s, pre(p, l)].into_iter().map(move |e| (i, e))).filter_map(move |(i, e)| Some((i, e?)))
}
