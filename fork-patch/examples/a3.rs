#[derive(Clone, Copy)]
pub struct E<'t> { pub k: &'t u8, pub n: usize }
pub fn note(_o: &u8, _e: &E<'_>) {}
pub fn order<'a>(l: &'a (u8, u8)) -> &'a u8 { &l.0 }
pub fn dup(e: E<'_>) -> bool { e.n > 1 }
pub enum S<'l> { A(&'l [u8]), B(&'l [u8]), C }
pub fn rows<'l, 't>(l: &(u8, u8), syms: &[S<'l>], ents: &[Option<E<'t>>], n: usize, out: &mut Vec<E<'t>>, why: &mut Vec<&'l [u8]>) {
    let mut i = 0;
    while i < n {
        let (s, e) = (&syms[i], ents[i]); i += 1;
        match *s {
            S::A(name) => {
                let Some(e) = e else { continue };
                if dup(e) { let r = E { k: e.k, n: 0 }; note(order(l), &r); }
                out.push(e); why.push(name);
            }
            S::B(_) | S::C => {}
        }
    }
}
