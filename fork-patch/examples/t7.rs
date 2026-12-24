#[derive(Clone,Copy)] pub struct E<'t> { pub m: &'t u8 }
#[derive(Clone,Copy)] pub struct Q<'t> { pub e: E<'t>, pub a: bool }
pub fn a<'t>(queue: &mut Vec<Q<'t>>) -> Vec<Q<'t>> {
    let mut late = Vec::new();
    for index in 0..queue.len() { let e = queue[index]; if e.a { late.push(e); } else { queue[0] = e; } }
    late
}
