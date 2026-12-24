pub struct P { pub s: Option<u32> }
pub struct T { pub v: Vec<P> }
pub struct E<'t>(&'t u8);
impl T { pub fn f(&self, _e: E<'_>) -> impl Iterator<Item = u32> + '_ { self.v.iter().map(|p| p.s.unwrap_or(0)) } }
