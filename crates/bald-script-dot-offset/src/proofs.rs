use super::{Base, BinOp, Expr, SectionRef, Sections, eval_assignment};
use bald_script_env::BaseEnv;
use std::mem::ManuallyDrop;

struct Section {
    base: u64,
    here: u64,
}

impl BaseEnv for Section {
    fn dot(&self) -> u64 {
        self.here
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        assert!(name == b"x");
        Some(self.base.wrapping_add(1))
    }
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        assert!(name == b"x");
        Some(SectionRef::Output(0))
    }
    fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
        None
    }
    fn section_ref(&self, _: &SectionRef) -> Option<(u64, u64)> {
        Some((self.base, 0))
    }
    fn headers_size(&self) -> u64 {
        0
    }
    fn max_page_size(&self) -> u64 {
        4096
    }
    fn common_page_size(&self) -> u64 {
        4096
    }
}

// The evaluator supplies a successful counter and section. The production
// assignment must preserve both even when the syntax alone would classify
// the expression as an offset.
// The script parser lowers ASSERT(x, ...) to . = . + 0 * ASSERT(x, ...).
#[kani::proof]
#[kani::stub(bald_script_expr::eval::eval_in_section, evaluated)]
#[kani::stub(super::Bases::base, super::Bases::assert_base)]
#[kani::stub(bald_script_expr::eval::eval_dot, dot)]
#[kani::unwind(3)]
fn section_symbol_assert_preserves_the_counter() {
    let (base, here): (u64, u64) = kani::any();
    let env = Section { base, here };
    let assertion = Expr::Assert(Box::new(Expr::Sym("x".into())), "m".into());
    let factor: u64 = kani::any();
    let product = Expr::Bin(BinOp::Mul, Box::new(Expr::Num(factor)), Box::new(assertion));
    let expression = ManuallyDrop::new(Expr::Bin(BinOp::Add, Box::new(Expr::Dot), Box::new(product)));
    // Only a zero multiplier makes this a counter-preserving ASSERT.
    assert!(super::is_section_assert(&expression) == (factor == 0));
    if factor != 0 {
        return;
    }
    let script = ManuallyDrop::new(Sections::default());
    assert!(super::is_offset(&expression, &env, &script, &SectionRef::Output(0)));
    let result = ManuallyDrop::new(eval_assignment(&expression, &env, Some(&SectionRef::Output(0)), true, &script));
    let Ok((counter, owner)) = &*result else { panic!() };
    assert!(*counter == here);
    assert!(matches!(owner, bald_script_expr::eval::SymbolSection::Section(SectionRef::Output(0))));
    kani::cover!(here == base && base != 0, "empty section at nonzero VMA");
    kani::cover!(here > base && base > 0, "assertion after data");
    kani::cover!(here == u64::MAX && base != 0, "no second base at the address limit");
}

// A section symbol has provenance. A section ASSERT goes through the
// ordinary evaluator, never the special path for moving the counter.
#[allow(dead_code, reason = "Kani substitution target")]
fn dot(
    _: &Expr,
    _: &dyn bald_script_env::Env,
    _: Option<&SectionRef>,
) -> bald_error_core::Result<(u64, bald_script_expr::eval::SymbolSection)> {
    unreachable!()
}

#[allow(dead_code, reason = "Kani substitution target")]
fn evaluated(
    _: &Expr,
    env: &dyn bald_script_env::Env,
    section: Option<&SectionRef>,
) -> bald_error_core::Result<(u64, bald_script_expr::eval::SymbolSection)> {
    Ok((env.dot(), bald_script_expr::eval::SymbolSection::Section(section.unwrap().clone())))
}

// Specialize the recursive base walk to this one AST. The two binary
// operations still use the production GNU base rules. The input symbol
// belongs to the current section and has no competing script definition.
#[allow(dead_code, reason = "Kani substitution target")]
impl super::Bases<'_> {
    fn assert_base(&mut self, e: &Expr, scope: Option<&SectionRef>) -> Option<Base> {
        assert!(self.script.commands().is_empty());
        let Expr::Bin(add, dot, product) = e else { unreachable!() };
        let Expr::Bin(mul, zero, assertion) = &**product else { unreachable!() };
        let Expr::Assert(condition, _) = &**assertion else { unreachable!() };
        let Expr::Sym(name) = &**condition else { unreachable!() };
        assert!(matches!(**dot, Expr::Dot) && matches!(**zero, Expr::Num(0)));
        let symbol = self.env.symbol_provenance(name).0.unwrap();
        let scaled = self.binary(*mul, self.number(scope), Base::Section(symbol), scope);
        Some(self.binary(*add, Self::here(scope), scaled, scope))
    }
}
