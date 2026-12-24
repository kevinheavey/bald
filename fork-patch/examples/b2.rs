pub fn note(_o: &u8) {}
pub fn f<'l>(b: bool, syms: &[Option<&'l [u8]>], i: usize, why: &mut Vec<&'l [u8]>) {
    match syms[i] {
        Some(name) => { if b { note(&0); } why.push(name); }
        None => {}
    }
}
