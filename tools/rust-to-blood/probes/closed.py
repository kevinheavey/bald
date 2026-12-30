# Structs with a lock of what refers to something or must be dropped, a field that is left out.
import random, re, sys
r = random.Random(int(sys.argv[1]))
print("""use std::sync::{Mutex, RwLock}; use std::cell::Cell; use std::collections::*;
pub struct Q<'a>(u32, &'a Cell<u32>); impl Drop for Q<'_> { fn drop(&mut self) { self.1.set(self.1.get() * 10 + self.0); } }
fn made(d: &Cell<u32>, k: u32) -> Option<Q<'_>> { d.set(d.get() + 100); if k > 3 { Some(Q(k, d)) } else { None } } #[derive(Default)] pub struct In { l: Mutex<Vec<&'static str>>, n: u32 }""")
T = ["Mutex<Option<Q<'a>>>",
     "Mutex<Vec<Q<'a>>>",
     "Option<Box<Mutex<Q<'a>>>>",
     'Mutex<Option<Box<dyn Fn(u32) -> u32 + Send>>>',
     "Mutex<Option<&'a str>>",
     "Mutex<Vec<&'a str>>",
     "RwLock<Option<Q<'a>>>",
     "[Mutex<Option<Q<'a>>>; 2]",
     "Mutex<HashMap<u32, Q<'a>>>",
     "Mutex<Q<'a>>",
     "Vec<Mutex<Q<'a>>>",
     "Mutex<(u32, Vec<Q<'a>>)>",
     "Mutex<BTreeMap<u32, &'a str>>",
     'In']
V = ['Default::default()',
     'Mutex::new(None)',
     'Mutex::new(Vec::new())',
     'None',
     'Mutex::new(made(d, 2))',
     'Mutex::new(made(d, 5))',
     'Mutex::new(vec![])',
     'Mutex::new(vec![Q(4, d)])',
     'Mutex::new(Some(Q(5, d)))',
     'Mutex::new(Some("a"))',
     'Some(Box::new(Mutex::new(Q(3, d))))',
     'RwLock::new(None)',
     '[Mutex::new(None), Mutex::new(Some(Q(6, d)))]',
     'Mutex::new(Q(9, d))',
     'Vec::new()',
     'Mutex::new((3, vec![]))',
     '{ d.set(55); Mutex::new(None) }',
     'std::array::from_fn(|i| { d.set(d.get() + i as u32 + 1); Mutex::new(None) })',
     'std::array::from_fn(|_| Mutex::new(None))',
     'Mutex::new(BTreeMap::new())',
     'In::default()',
     'In { l: Mutex::new(vec!["a"]), n: 2 }']
U = ['let w = W { k: 1, l: X }; t = w.k;',
     'let W { k, l } = W { k: 1, l: X }; t = k; drop(l);',
     'let W { k, .. } = W { k: 1, l: X }; t = k;',
     'let w = W { k: 1, l: X }; let w = W { k: 2, ..w }; t = w.k;',
     'let mut w = W { k: 1, l: X }; w.l = X; t = w.k;',
     'let w = W { k: 1, l: X }; { t = w.l.is_poisoned() as u32; }',
     'let w = W { k: 1, l: X }; { let l = w.l.lock().unwrap(); t = l.len() as u32; }',
     'let v = vec![W { k: 1, l: X }]; for w in &v { t += w.k; }',
     'let w = Y(4, X); t = w.0;',
     'let w = [4].map(|k| Y(k, X)); t = w[0].0;',
     'let w = Z::A(X, 3); t = match &w { Z::A(_, x) => *x, _ => 0 };',
     'let w = Z::C { l: X }; t = matches!(w, Z::B) as u32;',
     'let w = { let l = X; W { k: 5, l } }; t = w.k;',
     'let l = X; let w = W { k: 3, l }; t = w.k;',
     'let w = W { k: { d.set(8); 1 }, l: X }; t = w.k;',
     'let w = W { k: 1, l: X }; let r = &w.l; let _ = r; t = w.k;',
     'let w = Some(W { k: 1, l: X }); t = w.map_or(3, |w| w.k);']
for a, t in enumerate(T):
    of = "<'a>" if "'a" in t else ""
    print(f"pub struct W{a}{of} {{ k: u32, l: {t} }} pub struct Y{a}{of}(u32, {t}); pub enum Z{a}{of} {{ A({t}, u32), B, C {{ l: {t} }} }}")
for k, (a, v, u) in enumerate(r.sample([(a, v, u) for a in range(len(T)) for v in V for u in U], 1500)):
    u = re.sub(r"\b([WYZ])\b", rf"\g<1>{a}", u).replace("X", v)
    print(f'pub fn c_{k}() -> String {{ let d = &Cell::new(0); let mut t = 0; {{ {u} }} format!("{{t}} {{}}", d.get()) }}')
