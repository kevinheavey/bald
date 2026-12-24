pub struct P { pub s: Option<u32> }
pub struct T { pub v: Vec<P> }
impl T { pub fn f(&self, _e: &u8) -> impl Iterator<Item = u32> + '_ { self.v.iter().map(|p| p.s.unwrap_or(0)) } }
