//! Whether a value assigned to `.` inside an output section is an offset
//! from the section's start or an address, by GNU ld's rules.
//!
//! GNU ld (manual, "The Section of an Expression"; `ldexp.c`) gives every
//! value a section: none for a plain number, the absolute section for an
//! absolute address, or an output section. Inside an output section an
//! absolute symbol reads as a number, and so does a difference of two
//! values in one section; a number assigned to `.` there is an offset from
//! the section start, anything else an address (gold PRs 13023 and 13163).
//!
//! ld.lld takes every value as an address and refuses one behind `.`. Run by
//! that name, Bald does the same for a number at or past `.`, which ld.lld
//! lays out, and keeps GNU ld's offset for one behind, which ld.lld refuses.
//! `ld`, `ld.gold` and the other names with LLD semantics keep the offset, as
//! scripts written for GNU ld and gold need.
//!
//! One exception departs from GNU ld (PR 32867): a location symbol (see
//! `bald-script-locations`, as `END = .;` between sections) reads as an
//! address inside a section, as in ld.lld, not as a number that gets the
//! section's start added a second time. Plus or minus a number it stays an
//! address; a number or location less it is a length, so gold PR 13163's
//! `. = RESERVE_TOP - RESERVE_START;` stays an offset. Its distance to an
//! address in a section is a length too where it is added to an address
//! (`. += END - ADDR(.a);`). Any other operator reads it as a number.
//!
//! Only the number-or-address decision is GNU's here: the LLD evaluator
//! still computes the value, which for a number is the same in both.

use bald_script_env::{Env, SectionRef};
use bald_script_expr::{Assign, Expr};
use bald_script_operators::BinOp;
use bald_script_sections::{Command, SecCommand, Sections};

/// How deep script symbols may refer to one another before giving up.
const DEPTH: u8 = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Base {
    Number,
    Absolute,
    Section(SectionRef),
    /// A location symbol read inside a section: an address, unlike GNU ld
    /// (PR 32867; see `bald-script-locations`).
    Location,
    /// The length from a location symbol to another address, or back. It is a
    /// number to an address it is added to. Alone it stays an address: GNU ld
    /// takes it as an offset only after it adds the section's start.
    Distance,
}

/// Whether `e`, assigned to `.`, is a section's `ASSERT(..)`, which the
/// parser writes as `. = . + 0 * ASSERT(..)`: it checks `.`, never moves it.
pub fn is_section_assert(e: &Expr) -> bool {
    let Expr::Bin(BinOp::Add, dot, scaled) = e else { return false };
    matches!((&**dot, &**scaled), (Expr::Dot, Expr::Bin(BinOp::Mul, zero, assert))
        if matches!(**zero, Expr::Num(0)) && matches!(**assert, Expr::Assert(..)))
}

/// Evaluate an assignment, accounting for GNU location-counter semantics.
#[inline]
pub fn eval_assignment(
    e: &Expr,
    env: &dyn Env,
    section: Option<&SectionRef>,
    dot: bool,
    script: &Sections,
) -> bald_error_core::Result<(u64, bald_script_expr::eval::SymbolSection)> {
    // GNU's location-counter rules (no `ADDR` of the section being laid
    // out, numbers as offsets) govern moves of `.`; a section's ASSERT
    // leaves it where it is.
    place(
        is_section_assert(e),
        dot,
        env.lld(),
        || bald_script_expr::eval::eval_dot(e, env, section),
        || bald_script_expr::eval::eval_in_section(e, env, section),
        |result| relative(result, e, env, section, script),
    )
}

/// Choose how a value assigned to `.` (if `dot`) or to a symbol is found.
#[inline(always)]
fn place<T, E>(
    assertion: bool,
    dot: bool,
    lld: bool,
    moved: impl FnOnce() -> Result<T, E>,
    value: impl FnOnce() -> Result<T, E>,
    relative: impl FnOnce(T) -> T,
) -> Result<T, E> {
    let checked = dot && assertion;
    if dot && !lld && !checked {
        return moved();
    }
    let result = value()?;
    Ok(if dot && !checked { relative(result) } else { result })
}

/// Add the section's start to a value of `.` that is an offset from it.
fn relative(
    result: (u64, bald_script_expr::eval::SymbolSection),
    e: &Expr,
    env: &dyn Env,
    section: Option<&SectionRef>,
    script: &Sections,
) -> (u64, bald_script_expr::eval::SymbolSection) {
    // GNU ld: a number assigned to `.` inside an output section is an offset
    // from the section's start (`.foo 0x10000 : { . = 4; }`; gold PRs 13023,
    // 13163). To ld.lld it is an address, unless that moves `.` backwards.
    if !(script.dot_addresses && result.0 >= env.dot())
        && let Some(section @ (SectionRef::Output(_) | SectionRef::Name(_))) = section
        && is_offset(e, env, script, section)
    {
        return (result.0.wrapping_add(bald_script_env::values::vma(env, section)), result.1);
    }
    result
}

/// Is `. = e` in output section `section` an offset from its start, as in
/// GNU ld? Unknown forms keep their address reading.
pub fn is_offset(e: &Expr, env: &dyn Env, script: &Sections, section: &SectionRef) -> bool {
    // Literal arithmetic needs no symbol lookups.
    plain_number(e) || Bases { env, script, depth: 0 }.base(e, Some(section)) == Some(Base::Number)
}

/// Arithmetic on literals only.
#[expect(clippy::wildcard_enum_match_arm)]
fn plain_number(expr: &Expr) -> bool {
    match expr {
        Expr::Num(_) | Expr::Constant(_) => true,
        Expr::Neg(a) | Expr::Not(a) | Expr::LogicalNot(a) | Expr::Log2Ceil(a) => plain_number(a),
        Expr::Bin(_, a, b) | Expr::Max(a, b) | Expr::Min(a, b) => plain_number(a) && plain_number(b),
        Expr::Cond(c, a, b) => plain_number(c) && plain_number(a) && plain_number(b),
        _ => false,
    }
}

struct Bases<'a> {
    env: &'a dyn Env,
    script: &'a Sections,
    depth: u8,
}

impl<'a> Bases<'a> {
    /// A literal: a number inside a section, absolute outside unless
    /// `LD_FEATURE("SANE_EXPR")`.
    fn number(&self, scope: Option<&SectionRef>) -> Base {
        if scope.is_some() || self.env.sane_expr() { Base::Number } else { Base::Absolute }
    }
    /// `.` and other addresses GNU ld makes relative to the current section.
    fn here(scope: Option<&SectionRef>) -> Base {
        scope.map_or(Base::Absolute, |section| Base::Section(section.clone()))
    }
    /// Operands from two different sections are both made absolute; a
    /// number takes the other operand's section.
    fn unify(l: Base, r: Base) -> (Base, Base) {
        let address = |base: &Base| matches!(base, Base::Absolute | Base::Section(_));
        let length = |base, other: &Base| if base == Base::Distance && address(other) { Base::Number } else { base };
        let l = length(l, &r);
        let r = length(r, &l);
        if l == r {
            (l, r)
        } else if l != Base::Number && r != Base::Number {
            (Base::Absolute, Base::Absolute)
        } else if r == Base::Number {
            (Base::Number, l)
        } else {
            (l, r)
        }
    }
    /// Only inside a section is a location distinct from a number.
    fn located(base: Base) -> Base {
        if base == Base::Location { Base::Number } else { base }
    }
    fn binary(&self, op: BinOp, l: Base, r: Base, scope: Option<&SectionRef>) -> Base {
        // A location plus or minus a number is an address; less a location it
        // is a length; any other use reads it as a number, as GNU ld does.
        // Adding two addresses makes sense only if one is really a length, as
        // `len = . - ADDR(.a)` of another section is in GNU ld's reading.
        let (l, r) = match (op, l, r) {
            (BinOp::Add, Base::Location, Base::Number | Base::Distance)
            | (BinOp::Add, Base::Number | Base::Distance, Base::Location)
            | (BinOp::Sub, Base::Location, Base::Number | Base::Distance)
            | (
                BinOp::Add,
                Base::Absolute | Base::Section(_) | Base::Location,
                Base::Absolute | Base::Section(_) | Base::Location,
            ) => return Base::Absolute,
            (BinOp::Sub, Base::Location, Base::Absolute | Base::Section(_))
            | (BinOp::Sub, Base::Absolute | Base::Section(_), Base::Location) => return Base::Distance,
            (BinOp::Sub, Base::Number | Base::Location, Base::Location) => return Base::Number,
            (_, l, r) => Self::unify(Self::located(l), Self::located(r)),
        };
        if op.is_comparison() {
            Base::Number
        } else if l == r {
            self.number(scope)
        } else {
            r
        }
    }
    fn base(&mut self, e: &Expr, scope: Option<&SectionRef>) -> Option<Base> {
        Some(match e {
            Expr::Num(_) => self.number(scope),
            Expr::Constant(_)
            | Expr::Length(_)
            | Expr::SizeOf(_)
            | Expr::AlignOf(_)
            | Expr::SizeOfHeaders
            | Expr::Defined(_)
            | Expr::Log2Ceil(_) => Base::Number,
            Expr::Dot | Expr::Origin(_) | Expr::SegmentStart(..) | Expr::Align(None, _) => Self::here(scope),
            Expr::Sym(name) => self.symbol(name.as_bytes(), scope)?,
            Expr::Addr(name) => Base::Section(self.env.section_identity(name.as_bytes())),
            // `--defsym` gives "the absolute address given by expression".
            Expr::LoadAddr(_) | Expr::Absolute(_) | Expr::CommandLine(_) => Base::Absolute,
            Expr::Neg(a) | Expr::Not(a) | Expr::LogicalNot(a) => Self::located(self.base(a, scope)?),
            // ld.lld's ASSERT yields `.`, a place, not its condition.
            Expr::Assert(..) if self.env.lld() => Self::here(scope),
            Expr::Assert(a, _) => self.base(a, scope)?,
            Expr::Bin(op, a, b) => {
                let l = self.base(a, scope)?;
                let r = self.base(b, scope)?;
                self.binary(*op, l, r, scope)
            }
            Expr::Chain(first, rest) => {
                let mut l = self.base(first, scope)?;
                for (op, b) in rest {
                    let r = self.base(b, scope)?;
                    l = self.binary(*op, l, r, scope);
                }
                l
            }
            Expr::Align(Some(a), b) | Expr::Max(a, b) | Expr::Min(a, b) => {
                let (l, r) = (self.base(a, scope)?, self.base(b, scope)?);
                Self::unify(l, r).1
            }
            Expr::Cond(c, a, b) => {
                let (l, r) = (self.base(a, scope)?, self.base(b, scope)?);
                // Only a choice between a number and an address reads the condition.
                if l == r || bald_script_expr::eval(c, self.env).ok()? != 0 { l } else { r }
            }
            Expr::DataSegmentAlign(..) | Expr::DataSegmentRelroEnd(..) | Expr::DataSegmentEnd(_) => {
                // GNU ld rejects these inside a section.
                if scope.is_some() {
                    return None;
                }
                Base::Absolute
            }
        })
    }
    /// A symbol in an absolute section reads as a number; one in an output
    /// section keeps it. A script symbol takes the section of its value as
    /// GNU ld would give it, which ld.lld does not: there `x = .` between
    /// sections is in a section, in GNU ld it is absolute. Inside a section
    /// an absolute location symbol is a location (GNU ld PR 32867).
    fn symbol(&mut self, name: &[u8], scope: Option<&SectionRef>) -> Option<Base> {
        let section = match self.definition(name) {
            Some((assign, at)) => {
                if self.depth >= DEPTH {
                    return None;
                }
                self.depth += 1;
                let base = self.base(&assign.expr, at.as_ref());
                self.depth -= 1;
                match base? {
                    Base::Section(section) => Some(section),
                    Base::Number | Base::Distance => at,
                    Base::Absolute | Base::Location => None,
                }
            }
            None => self.env.symbol_provenance(name).0,
        };
        Some(match section {
            Some(section) => Base::Section(section),
            None if scope.is_some() && bald_script_locations::is_location(self.script, name) => Base::Location,
            None => self.number(scope),
        })
    }
    /// The script's last effective assignment to `name` and the output
    /// section it is in, if any.
    fn definition(&self, name: &[u8]) -> Option<(&'a Assign, Option<SectionRef>)> {
        let script = self.script;
        let assign = script.effective_assignments().filter(|a| a.name == name).last()?;
        for command in script.commands().iter() {
            match command {
                Command::Assign(a) if std::ptr::eq(a, assign) => return Some((assign, None)),
                Command::Output(os) => {
                    let found = os.body.iter().filter_map(SecCommand::assign).any(|a| std::ptr::eq(a, assign));
                    if found {
                        return Some((assign, Some(self.env.section_identity(os.name.as_bytes()))));
                    }
                }
                Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => {}
            }
        }
        None
    }
}

#[cfg(test)]
mod tests;
