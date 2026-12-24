use bald_layout_script_loadaddr::{
    evaluate,
    settled::{Read, Settled},
};
use bald_script_env::{BaseEnv, SectionRef};
use bald_script_expr::Expr;
use bald_script_operators::BinOp;
use rustc_hash::FxHashMap;
use std::cell::{Cell, RefCell};

#[derive(Default)]
struct Sections {
    sizes: RefCell<FxHashMap<Vec<u8>, u64>>,
    base: Cell<u64>,
    reads: Cell<usize>,
}
impl BaseEnv for Sections {
    fn dot(&self) -> u64 {
        self.base.get()
    }
    fn symbol(&self, _: &[u8]) -> Option<u64> {
        Some(self.base.get())
    }
    fn section_exists(&self, _: &[u8]) -> bool {
        true
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        self.reads.set(self.reads.get() + 1);
        Some((0, self.sizes.borrow().get(name).copied().unwrap_or(0)))
    }
    fn headers_size(&self) -> u64 {
        64
    }
    fn max_page_size(&self) -> u64 {
        4096
    }
    fn common_page_size(&self) -> u64 {
        4096
    }
}
fn sum(left: Expr, right: Expr) -> Expr {
    Expr::Bin(BinOp::Add, Box::new(left), Box::new(right))
}
/// `s0 : AT(root)`, and each `sN : AT(LOADADDR(sN-1) + SIZEOF(sN-1))`.
fn chain(root: Expr, length: usize) -> FxHashMap<Vec<u8>, Expr> {
    let mut bases = FxHashMap::from_iter([(b"s0".to_vec(), root)]);
    for index in 1..length {
        let previous = || format!("s{}", index - 1).into();
        bases.insert(format!("s{index}").into_bytes(), sum(Expr::LoadAddr(previous()), Expr::SizeOf(previous())));
    }
    bases
}
/// Place the sections one after another, each asking for its load address.
fn place(bases: &FxHashMap<Vec<u8>, Expr>, env: &Sections, settled: Option<&Settled>, stable: bool) -> Vec<u64> {
    env.sizes.borrow_mut().clear();
    (0..bases.len())
        .map(|index| {
            let name = format!("s{index}").into_bytes();
            env.sizes.borrow_mut().insert(name.clone(), index as u64 % 7);
            let placed = env.sizes.borrow();
            let fixed = |read: Read<'_>| match read {
                Read::Symbol(_) => true,
                Read::Section(name) | Read::LoadAddress(name) | Read::Alignment(name) => placed.contains_key(name),
                Read::Output(_) => false,
            };
            let loads = settled.map(|settled| (settled, &fixed as _));
            evaluate(&bases[&name], env, None, &|name| bases.get(name), &|| stable, loads).unwrap()
        })
        .collect()
}

#[test]
fn a_chain_is_walked_once_and_a_changed_name_walks_it_again() {
    for stable in [false, true] {
        let bases = chain(Expr::Sym("start".into()), 400);
        let (env, settled) = (Sections::default(), Settled::default());
        env.base.set(0x1000);
        let expected = place(&bases, &env, None, stable);
        assert!(env.reads.replace(0) > 400 * 100);
        assert_eq!(place(&bases, &env, Some(&settled), stable), expected);
        assert!(env.reads.replace(0) < 400 * 4);

        env.base.set(0x9000);
        settled.forget(b"other");
        // The first section's own expression has no `LOADADDR` to keep.
        assert_eq!(place(&bases, &env, Some(&settled), stable)[1..], expected[1..]);
        settled.forget(b"start");
        assert_eq!(place(&bases, &env, Some(&settled), stable), place(&bases, &env, None, stable));
        assert_ne!(place(&bases, &env, None, stable), expected);
    }
}

#[test]
fn what_may_change_is_not_kept() {
    let dot = Expr::Dot;
    let conditional = Expr::Cond(Box::new(Expr::Dot), Box::new(Expr::Num(1)), Box::new(Expr::Num(2)));
    for (root, stable) in [(dot.clone(), false), (dot, true), (conditional.clone(), false), (conditional, true)] {
        let bases = chain(sum(root, Expr::SizeOf("s0".into())), 5);
        let (env, settled) = (Sections::default(), Settled::default());
        for base in [0, 0x4000] {
            env.base.set(base);
            assert_eq!(place(&bases, &env, Some(&settled), stable), place(&bases, &env, None, stable));
        }
    }
    // An unplaced section, a paused pass, and an expression of a section.
    let bases = chain(Expr::SizeOf("later".into()), 2);
    let (env, settled) = (Sections::default(), Settled::default());
    let ask = |scope: Option<&SectionRef>, fixed: bool| {
        let fixed = |_: Read<'_>| fixed;
        evaluate(&bases[&b"s1"[..]], &env, scope, &|name| bases.get(name), &|| true, Some((&settled, &fixed))).unwrap()
    };
    let resize = |size| env.sizes.borrow_mut().insert(b"later".to_vec(), size);
    for (size, scope, fixed, paused) in
        [(1, None, false, false), (2, None, true, true), (3, Some(SectionRef::Undefined), true, false)]
    {
        resize(size);
        settled.pause(paused);
        assert_eq!(ask(scope.as_ref(), fixed), size);
        settled.pause(false);
        resize(size + 10);
        assert_eq!(ask(None, false), size + 10);
    }
    resize(7);
    assert_eq!(ask(None, true), 7);
    resize(8);
    assert_eq!(ask(None, true), 7);
    settled.forget(b"later");
    assert_eq!(ask(None, true), 8);
}
