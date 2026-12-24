#[derive(Clone, Copy)]
pub enum Rel<'l> { Full(&'l [u64]), Compact(&'l [u32]) }
impl<'l> Rel<'l> { pub fn len(self) -> usize { match self { Rel::Full(x) => x.len(), Rel::Compact(x) => x.len() } } }
pub fn read<'l>(d: &'l [u64], t: &u32) -> Result<Rel<'l>, ()> { if *t == 0 { Err(()) } else { Ok(Rel::Full(d)) } }
pub fn f<'l>(d: &'l [u64], g: bool) -> Result<usize, ()> {
    let rows = read(d, &1)?;
    let c = rows.len();
    let mut n = 0;
    if g { n += c; }
    Ok(n + rows.len())
}
