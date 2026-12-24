#[derive(Clone,Copy)] pub struct E<'t> { pub m: &'t u8 } #[derive(Clone,Copy)] pub struct Q<'t> { pub e: E<'t>, pub a: bool, pub g: bool }
#[derive(Clone,Copy)] pub enum W { F(u32), N }
pub type C<'l> = (&'l [u8], W);
pub fn a<'t,'l>(queue: &mut Vec<Q<'t>>, causes: &mut Vec<C<'l>>, w: bool, o: bool) -> Vec<(Q<'t>, Option<C<'l>>)> {
    let is_late = |e: &Q<'_>| e.a && !(o && e.g);
    if !queue.iter().any(is_late) { return Vec::new(); }
    let mut late = Vec::new(); let mut kept = 0;
    for index in 0..queue.len() { let e = queue[index]; let c = w.then(|| causes[index]);
      if is_late(&e) { late.push((e, c)); } else { queue[kept] = e; if let Some(c) = c { causes[kept] = c; } kept += 1; } }
    queue.truncate(kept); causes.truncate(if w { kept } else { causes.len() }); late
}
