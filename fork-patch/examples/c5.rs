pub fn note(_o: &u8) {}
pub enum S<'l> { A(&'l [u8]), C }
pub fn f<'l>(syms: &[S<'l>], n: usize, b: bool, why: &mut Vec<&'l [u8]>) {
    let mut i = 0;
    while i < n { let s = &syms[i]; i += 1; match *s { S::A(name) => { if b { note(&0); } why.push(name); } S::C => {} } }
}
