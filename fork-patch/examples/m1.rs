#[derive(Clone,Copy)] pub struct E<'t> { pub k: usize, pub m: std::marker::PhantomData<&'t u8> }
pub fn f(r: &[Option<E<'_>>], i: usize) -> usize { let Some(e) = r[i] else { return 0 }; e.k }
pub fn g(r: &[Option<usize>], i: usize) -> usize { let Some(e) = r[i] else { return 0 }; e }
pub fn h(r: &[Option<E<'_>>], i: usize) -> usize { let Some(Some(e)) = r.get(i) else { return 0 }; e.k }
