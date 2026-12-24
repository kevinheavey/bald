#[derive(Clone, Copy)]
pub struct E<'t> { pub k: &'t u8, pub n: usize }
pub fn note(_o: &u8) {}
pub fn f<'t>(es: &[Option<E<'t>>], n: usize, b: bool, out: &mut Vec<E<'t>>) { let mut i = 0; while i < n { let e = es[i]; i += 1; if let Some(e) = e { if b { note(&0); } out.push(e); } } }
