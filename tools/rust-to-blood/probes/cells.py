# Cells and locks in a struct, read and changed in the middle of expressions.
import random,sys
seed=int(sys.argv[1]); R=random.Random(seed*7919); N=70
print('''use std::{cell::*, collections::*, sync::*};
#[derive(Default)] pub struct Q { v: RefCell<Vec<i32>>, w: RefCell<Vec<i64>>, m: RefCell<BTreeMap<i32, i32>>, p: RefCell<(i32, Option<i32>)>, c: Cell<i32>, k: Mutex<Vec<u8>>, j: Mutex<i32>, l: Mutex<Vec<String>>, o: OnceCell<Vec<u16>>, z: OnceCell<i32>, s: RefCell<String> }
impl Q {
 fn add(&self, x: i32) -> i32 { self.c.set(self.c.get().wrapping_add(x)); self.c.get() }
 fn pv(&self, x: i32) -> i32 { let mut g = self.v.borrow_mut(); g.push(x); g.len() as i32 }
 fn pk(&self, x: i32) -> i32 { let mut g = self.k.lock().unwrap(); g.push(x as u8); g.len() as i32 }
 fn vv(&self) -> i32 { self.v.borrow_mut().pop().unwrap_or(-1) }
 fn jj(&self, x: i32) -> i32 { let mut g = self.j.lock().unwrap(); *g = g.wrapping_mul(3).wrapping_add(x); *g }
 fn mm(&self, x: i32) -> i32 { self.m.borrow_mut().insert(x % 4, x).unwrap_or(-7) }
 fn oo(&self) -> &[u16] { self.o.get_or_init(|| { self.add(100); vec![self.c.get() as u16 % 50, 3, 4] }) }
 fn zz(&self) -> i32 { *self.z.get_or_init(|| self.add(7)) }
 fn show(&self) -> String { let p0 = self.p.borrow().0; let p1 = self.p.borrow().1; format!("{:?} {:?} {:?} {:?} {} {:?} {} {:?} {:?}", self.v.borrow().clone(), self.w.borrow().clone(), self.m.borrow().clone(), (p0, p1), self.c.get(), self.k.lock().unwrap().clone(), self.jj(0), self.l.lock().unwrap().clone(), self.s.borrow().clone()) }
}''')
# held: set of fields whose guard is alive
def num(d,h):
    r=R.random
    c=[lambda:(lambda n:f'({n}i32)' if n<0 else f'{n}i32')(R.randint(-4,9)),lambda:'a',lambda:'b',lambda:'self.c.get()']
    if d>0:
        f=lambda:num(d-1,h)
        c+=[lambda:f'self.add({f()})',lambda:f'{f()}.wrapping_add({f()})',lambda:f'({f()}).wrapping_mul({f()})',lambda:f'(if {cond(d-1,h)} {{ {f()} }} else {{ {f()} }})',
            lambda:f'({f()}).max({f()})']
        if 'v' not in h: c+=[lambda:f'self.pv({f()})',lambda:'self.vv()',lambda:'(self.v.borrow().len() as i32)',lambda:'self.v.borrow().iter().fold(0i32, |x, y| x.wrapping_add(*y))',lambda:f'self.v.borrow().get(1).copied().unwrap_or({R.randint(-3,3)})',lambda:f'self.v.borrow_mut().pop().map_or({R.randint(0,5)}, |x| x ^ 1)']
        if 'k' not in h: c+=[lambda:f'self.pk({f()})',lambda:'(self.k.lock().unwrap().len() as i32)',lambda:'(self.k.lock().unwrap().pop().unwrap_or(9) as i32)']
        if 'j' not in h: c+=[lambda:f'self.jj({f()})',lambda:'*self.j.lock().unwrap()']
        if 'm' not in h: c+=[lambda:f'self.mm({f()})',lambda:f'self.m.borrow().get(&{R.randint(0,3)}).copied().unwrap_or(2)',lambda:'(self.m.borrow().values().count() as i32)']
        if 'p' not in h: c+=[lambda:'self.p.borrow().0',lambda:'self.p.borrow_mut().1.take().unwrap_or(5)']
        if 'l' not in h: c+=[lambda:'(self.l.lock().unwrap().len() as i32)']
        if 's' not in h: c+=[lambda:'(self.s.borrow().len() as i32)']
        c+=[lambda:'self.zz()',lambda:'(self.oo()[1] as i32)',lambda:'self.oo().iter().map(|x| *x as i32).sum::<i32>()',lambda:'self.z.get().copied().unwrap_or(-2)']
    for x,t in (('v','(g_v.len() as i32)'),('k','(g_k.len() as i32)'),('j','*g_j'),('p','g_p.0'),('m','(g_m.len() as i32)')):
        if x in h and x.upper() not in h: c+=[lambda t=t:t]*3
    return R.choice(c)()
def cond(d,h):
    c=[f'{num(d,h)} > {num(0,h)}',f'{num(d,h)} % 2 == 0']
    if d>0: c+=[f'({cond(d-1,h)} && {cond(d-1,h)})',f'({cond(d-1,h)} || {cond(d-1,h)})']
    if 'v' not in h: c+=['self.v.borrow().is_empty()',f'self.v.borrow().contains(&{R.randint(-2,5)})']
    if 'k' not in h: c+=['self.k.lock().unwrap().is_empty()']
    return R.choice(c)
def block(n,d,h,loop,lam=False):
    out=[]; h=set(h)
    for _ in range(n):
        r=R.random(); e=lambda:num(2,h)
        free=[x for x in 'vkjmp' if x not in h]
        if r<.16 and free:
            x=R.choice(free); how='lock().unwrap()' if x in 'kj' else 'borrow_mut()'
            use={'v':f'g_v.push({num(1,h|{x,x.upper()})});','k':f'g_k.push({num(1,h|{x,x.upper()})} as u8);','j':f'*g_j = g_j.wrapping_add({num(0,h|{x,x.upper()})});','m':f'g_m.insert({num(0,h|{x,x.upper()})}, 5);','p':f'g_p.1 = Some({num(0,h|{x,x.upper()})});'}[x]
            out.append(f'let mut g_{x} = self.{x}.{how}; {use}'); h.add(x)
        elif r<.24 and d>0: out.append('{ '+block(R.randint(1,3),d-1,h,loop)+' }')
        elif r<.36 and d>0: out.append(f'if {cond(1,h)} {{ {block(R.randint(1,2),d-1,h,loop)} }}'+(f' else {{ {block(1,d-1,h,loop)} }}' if R.random()<.4 else ''))
        elif r<.46 and d>0: out.append(f'for i in 0..{R.randint(1,4)} {{ a = a.wrapping_add(i); {block(R.randint(1,3),d-1,h,True)} }}')
        elif r<.52 and d>0 and 'v' not in h: 
            out.append(R.choice([f'while let Some(x) = self.v.borrow_mut().pop() {{ b ^= x; {block(1,0,h|{"v","V"},True)} }}',f'if let Some(x) = self.v.borrow().first().copied() {{ b = x; {block(1,0,h|{"v","V"},loop)} }}',f'let t = self.v.borrow().clone(); for x in t {{ b = b.wrapping_add(x); {block(1,0,h,True)} }}',f'match self.v.borrow().last() {{ Some(x) => b = *x, None => a += 1 }}',f'for x in self.v.borrow().iter() {{ b ^= *x; {block(1,0,h|{"v","V"},True)} }}']))
        elif r<.58: out.append(f'if {cond(0,h)} {{ return {R.choice(["None",f"Some({e()})"])}; }}')
        elif r<.63 and loop: out.append(f'if {cond(0,h)} {{ {R.choice(["break","continue"])}; }}')
        elif r<.67: out.append(f'let q = ({e()} > {R.randint(-3,6)}).then_some({e()})?; a ^= q;')
        else:
            c=[f'a = {e()};',f'b = b.wrapping_sub({e()});',f'let a2 = [{e()}, {e()}, {e()}]; a = a2[(b & 1) as usize];',f'let (x, y) = ({e()}, {e()}); b = x ^ y;']
            if 'v' not in h: c+=[f'self.v.borrow_mut().push({num(1,h|{"v","V"})});','self.v.borrow_mut().reverse();',f'self.v.borrow_mut().retain(|x| *x != {R.randint(0,4)});',f'if let Some(x) = self.v.borrow_mut().last_mut() {{ *x += 1; }}','let t = self.v.take(); a += t.len() as i32;',f'let t = self.v.replace(vec![a]); b ^= t.len() as i32;']
            if 'k' not in h: c+=['self.k.lock().unwrap().push(b as u8);','self.k.lock().unwrap().clear();','let t = std::mem::take(&mut *self.k.lock().unwrap()); a ^= t.len() as i32;']
            if 'j' not in h: c+=['*self.j.lock().unwrap() ^= 5;']
            if 'l' not in h: c+=['self.l.lock().unwrap().push(format!("{a}"));']
            if 's' not in h: c+=['self.s.borrow_mut().push_str(&a.to_string());','self.s.borrow_mut().push(\'x\');']
            if 'p' not in h: c+=['self.p.borrow_mut().0 += 1;',f'let t = self.p.borrow().1; a ^= t.unwrap_or(4);','self.p.borrow_mut().1 = Some(b);']
            if 'm' not in h: c+=['*self.m.borrow_mut().entry(a & 3).or_insert(b) ^= 1;','self.m.borrow_mut().remove(&(b & 3));']
            if 'v' in h and 'V' not in h: c+=['g_v.pop();','g_v.push(b);','b ^= g_v.iter().fold(0i32, |x, y| x.wrapping_mul(3) ^ *y);']
            if 'k' in h: c+=['g_k.truncate(2);','g_k.insert(0, 1);']
            if 'j' in h: c+=['*g_j ^= 9;']
            if 'p' in h: c+=['g_p.0 ^= 9;','a ^= g_p.1.take().unwrap_or(1);']
            out.append(R.choice(c))
    return ' '.join(out)
for i in range(N):
    b=block(R.randint(2,5),2,set(),False)
    print(f'impl Q {{ fn f{i}(&self, mut a: i32, mut b: i32) -> Option<i32> {{ {b} Some(a ^ b) }} }}')
    print(f'pub fn c_l{i}() -> String {{ let q = Q::default(); q.pv(3); q.pv(4); q.pk(2); let r1 = q.f{i}(1, 2); let r2 = q.f{i}(-3, 5); let r3 = q.f{i}(4, 0); format!("{{r1:?}} {{r2:?}} {{r3:?}} {{}}", q.show()) }}')
