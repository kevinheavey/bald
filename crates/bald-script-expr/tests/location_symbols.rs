//! Location symbols (GNU ld PR 32867): the evaluator asks
//! `symbol_from_dot` about a section-less symbol only inside an output
//! section. Environments that evaluate only outside sections (program
//! header, MEMORY, FILL/TYPE, PE planning, GC roots, cross-reference and
//! condition environments) therefore cannot see the rule, and need not
//! implement it.
use bald_script_env::{BaseEnv, SectionRef};
use bald_script_expr::Expr;
use bald_script_expr::eval::{SymbolSection, eval_data, eval_dot, eval_in_section, eval_load_query};
use bald_script_operators::BinOp;
use std::cell::Cell;

/// `.b` at 0x2000 holds `.`; `loc` (0x1008) is a location symbol, `lit`
/// (0x10) a literal one; neither has a section.
struct Context {
    asked: Cell<u32>,
}
impl BaseEnv for Context {
    fn dot(&self) -> u64 {
        0x2004
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        Some(if name == b"loc" { 0x1008 } else { 0x10 })
    }
    fn symbol_from_dot(&self, name: &[u8]) -> bool {
        self.asked.set(self.asked.get() + 1);
        name == b"loc"
    }
    fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
        Some((0x2000, 0x100))
    }
    fn section_ref(&self, _: &SectionRef) -> Option<(u64, u64)> {
        Some((0x2000, 0x100))
    }
    fn headers_size(&self) -> u64 {
        0
    }
    fn max_page_size(&self) -> u64 {
        0x1000
    }
    fn common_page_size(&self) -> u64 {
        0x1000
    }
}
fn sym(name: &str) -> Expr {
    Expr::Sym(name.into())
}
fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op, Box::new(a), Box::new(b))
}

#[test]
fn outside_sections_never_ask() {
    let env = Context { asked: Cell::new(0) };
    let e = bin(BinOp::Add, sym("loc"), sym("lit"));
    assert_eq!(bald_script_expr::eval(&e, &env).unwrap(), 0x1018);
    assert_eq!(eval_data(&e, &env).unwrap(), 0x1018);
    assert_eq!(eval_in_section(&e, &env, None).unwrap().0, 0x1018);
    assert_eq!(eval_dot(&e, &env, None).unwrap().0, 0x1018);
    assert_eq!(eval_load_query::<false>(&e, &env, None, None).unwrap(), 0x1018);
    assert_eq!(env.asked.get(), 0);
}

#[test]
fn inside_a_section_a_location_is_an_address() {
    let env = Context { asked: Cell::new(0) };
    let section = SectionRef::Name(".b".into());
    let at = |e: &Expr| eval_dot(e, &env, Some(&section)).unwrap();
    // Location plus or minus a number: an address.
    assert_eq!(at(&bin(BinOp::Add, sym("loc"), Expr::Num(0x10))), (0x1018, SymbolSection::Absolute));
    assert_eq!(at(&bin(BinOp::Sub, sym("loc"), sym("lit"))), (0xff8, SymbolSection::Absolute));
    // A number less a location, or two locations' difference: an offset.
    assert_eq!(at(&bin(BinOp::Sub, Expr::Num(0x2008), sym("loc"))).0, 0x2000 + 0x1000);
    assert_eq!(at(&bin(BinOp::Sub, sym("loc"), sym("loc"))).0, 0x2000);
    // So is the distance to an address in a section, either way round.
    assert_eq!(at(&bin(BinOp::Sub, sym("loc"), Expr::Dot)).0, 0x2000 + 0x1008u64.wrapping_sub(0x2004));
    assert_eq!(at(&bin(BinOp::Sub, Expr::Dot, sym("loc"))).0, 0x2000 + 0xffc);
    // Literal symbols stay numbers, offsets from the section start.
    assert_eq!(at(&bin(BinOp::Add, sym("lit"), Expr::Num(4))).0, 0x2014);
    // Any other operator reads the location as a number, as GNU ld does.
    assert_eq!(at(&bin(BinOp::Mul, sym("loc"), Expr::Num(1))).0, 0x2000 + 0x1008);
    // MAX with `.` follows GNU's relative/absolute rule: an address.
    assert_eq!(at(&Expr::Max(Box::new(Expr::Dot), Box::new(sym("loc")))).0, 0x2004);
    assert!(env.asked.get() > 0);
}
