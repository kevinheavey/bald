pub struct Table<'l> { pub names: Vec<&'l [u8]> }
pub fn or<'a, 'l: 'a>(t: &Table<'l>, s: &'a [u8], all: bool) -> Option<&'a [u8]> {
    let name = if t.names.is_empty() { s } else { t.names[0] };
    if all || name.len() == s.len() { Some(name) } else { None }
}
