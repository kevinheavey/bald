pub struct Table<'a> { pub names: Vec<&'a [u8]> }
fn pick<'a, 'l: 'a>(t: &Table<'l>, s: &'a [u8]) -> &'a [u8] { if s.len() > 8 { s } else { t.names[0] } }
pub fn or<'a>(t: &Table<'a>, all: bool) -> Option<&'a [u8]> {
    let g = &t.names[1];
    let name = pick(t, *g);
    (all || name == *g).then_some(name)
}
