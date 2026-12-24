use crate::Expr;
/// What a caller already knows of a condition's truth.
pub type Conditions<'a> = &'a dyn Fn(&Expr) -> Option<bool>;
use bald_script_env::values::{offset_end, vma};
use bald_script_env::{DotProvenance, Env, SectionRef, SymbolOrigin};
use bald_script_operators::{BinOp, ConstantKind, align_n, alignment, data_segment_base};
#[derive(Clone, Debug, PartialEq, Eq)]
enum Base {
    Number,
    Absolute,
    ForcedAbsolute(SectionRef),
    ForcedOffset(SectionRef),
    DotSection(SectionRef),
    FutureDot(SectionRef),
    Offset(SectionRef),
    Section(SectionRef),
    Input(SectionRef),
    ForcedInput(SectionRef),
    /// A location symbol read inside an output section (GNU ld PR 32867).
    Location,
    /// A section's address less a location, give or take numbers. GNU ld keeps
    /// it in that section, so a symbol assigned it is the length itself. Any
    /// other use reads a number.
    Length(SectionRef),
}
#[derive(Clone, Debug)]
struct Val {
    value: u64,
    base: Base,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymbolSection {
    Absolute,
    Dot,
    DotIn(SectionRef),
    Section(SectionRef),
    BodyDot(SectionRef),
    Input(SectionRef),
}
type Error = bald_error::Diagnostic;
/// A location used where only a number makes sense reads as one, as in GNU ld.
fn located(v: Val) -> Val {
    if matches!(v.base, Base::Location | Base::Length(_)) { Val { base: Base::Number, ..v } } else { v }
}
fn forced(base: &Base) -> bool {
    matches!(base, Base::ForcedAbsolute(_) | Base::ForcedInput(_))
}
fn malformed(diagnostic: Error) -> bald_error_core::Error {
    bald_error::categorize(bald_error_core::ErrorKind::InvalidInput, diagnostic)
}
enum SectionQuery {
    Addr,
    LoadAddr,
    SizeOf,
    AlignOf,
}
struct Evaluator<'a> {
    env: &'a dyn Env,
    section: Option<&'a SectionRef>,
    sane: bool,
    lld: bool,
    from_dot: bool,
    data: bool,
    dot_assignment: bool,
    command_line: bool,
    invalid: bool,
    /// Whether `.` was assigned from a location defined later: a number but for its distances.
    later: bool,
    conditions: Option<Conditions<'a>>,
}
#[expect(clippy::wildcard_enum_match_arm)]
impl<'a> Evaluator<'a> {
    fn new(env: &'a dyn Env, section: Option<&'a SectionRef>) -> Self {
        Self {
            env,
            section,
            sane: env.sane_expr(),
            lld: env.lld(),
            from_dot: false,
            data: false,
            dot_assignment: false,
            command_line: false,
            invalid: false,
            later: false,
            conditions: None,
        }
    }
    fn command_line_zero(&self) -> Val {
        let section = SectionRef::Output(0);
        Val { value: 0u64.wrapping_sub(vma(self.env, &section)), base: Base::Section(section) }
    }
    fn absolute(&self, v: &Val) -> u64 {
        if self.lld {
            return v.value;
        }
        match &v.base {
            Base::Number => match self.section {
                Some(section) => v.value.wrapping_add(vma(self.env, section)),
                None => v.value,
            },
            Base::Absolute | Base::Location | Base::Length(_) => v.value,
            Base::Input(s)
            | Base::ForcedInput(s)
            | Base::Section(s)
            | Base::DotSection(s)
            | Base::FutureDot(s)
            | Base::Offset(s)
            | Base::ForcedAbsolute(s)
            | Base::ForcedOffset(s) => v.value.wrapping_add(vma(self.env, s)),
        }
    }
    fn scalar_expr(&mut self, e: &Expr) -> Result<u64, Error> {
        if self.lld && matches!(e, Expr::Dot) {
            if self.data {
                return Err("unable to get location counter value".into());
            }
            self.from_dot = true;
            return Ok(self.env.dot());
        }
        Ok(self.eval(e)?.value)
    }
    fn make_abs(&mut self, v: Val) -> Val {
        self.from_dot = false;
        // Unlike `absolute`, this leaves a number without the current section's start.
        let value = if v.base == Base::Number { v.value } else { self.absolute(&v) };
        Val { value, base: Base::Absolute }
    }
    fn rel_from_abs(&mut self, value: u64) -> Val {
        self.from_dot = true;
        if self.lld {
            let dot = self.section.map_or_else(|| self.env.dot_provenance(), |s| DotProvenance::Address(s.clone()));
            let base = match dot {
                DotProvenance::EarlyOffset(section) => Base::Offset(section),
                DotProvenance::Address(section) if self.future_dot(&section, value) => Base::FutureDot(section),
                DotProvenance::Address(section) => Base::DotSection(section),
                DotProvenance::Absolute => Base::Absolute,
            };
            let value = self.end_offset(value, &base);
            return Val { value, base };
        }
        match self.section {
            Some(section) => {
                Val { value: value.wrapping_sub(vma(self.env, section)), base: Base::Section(section.clone()) }
            }
            None => Val { value, base: Base::Absolute },
        }
    }
    fn end_offset(&mut self, value: u64, base: &Base) -> u64 {
        match base {
            Base::Offset(s) | Base::ForcedOffset(s) if value == u64::MAX => offset_end(self.env, self.section, s),
            // Before an output section is placed, LLD reads `.` against its
            // address-zero placeholder, whose end marker no address reaches.
            Base::DotSection(s) if !self.env.section_ref_processed(s) => value,
            Base::Section(s) | Base::DotSection(s) | Base::ForcedAbsolute(s) => self
                .env
                .section_ref(s)
                .filter(|(address, _)| value == address.wrapping_sub(1))
                .map_or(value, |(address, _)| address.wrapping_add(offset_end(self.env, self.section, s))),
            Base::Input(_) | Base::ForcedInput(_) | Base::Offset(_) | Base::ForcedOffset(_) | Base::FutureDot(_) => {
                value
            }
            Base::Number | Base::Absolute | Base::Location | Base::Length(_) => {
                self.from_dot = false;
                value
            }
        }
    }
    fn future_dot(&self, section: &SectionRef, value: u64) -> bool {
        value == vma(self.env, section).wrapping_sub(1) && !self.env.section_ref_processed(section)
    }
    fn number(&mut self, value: u64) -> Val {
        if self.lld {
            self.from_dot = false;
        }
        let base = if self.lld || (self.section.is_none() && !self.sane) { Base::Absolute } else { Base::Number };
        Val { value, base }
    }
    fn plain(&mut self, value: u64) -> Val {
        if self.lld {
            return self.number(value);
        }
        Val { value, base: Base::Number }
    }
    fn unify(&mut self, l: Val, r: Val) -> (Val, Val) {
        let (mut l, mut r) = if self.later { (located(l), located(r)) } else { (l, r) };
        if l.base != r.base {
            if l.base != Base::Number && r.base != Base::Number {
                r = self.make_abs(r);
                l = self.make_abs(l);
            } else if r.base == Base::Number {
                r.base = std::mem::replace(&mut l.base, Base::Number);
            }
        }
        (l, r)
    }
    fn binary_right(&mut self, op: BinOp, l: Val, rhs: &Expr) -> Result<Val, Error> {
        let skip = self.lld
            && match op {
                BinOp::AndAnd => l.value == 0,
                BinOp::OrOr => l.value != 0,
                _ => false,
            };
        let r = if skip { self.number(u64::from(op == BinOp::OrOr)) } else { self.eval(rhs)? };
        self.binary(op, l, r)
    }
    fn binary(&mut self, op: BinOp, l: Val, r: Val) -> Result<Val, Error> {
        if !self.lld {
            // A location (GNU ld PR 32867) plus or minus a number is an address;
            // to or from another address it is a length; other uses read a number.
            let address = |v: &Val| !matches!(v.base, Base::Number | Base::Length(_));
            if op == BinOp::Sub && address(&l) && address(&r) && [&l, &r].iter().any(|v| v.base == Base::Location) {
                let value = self.absolute(&l).wrapping_sub(self.absolute(&r));
                let base = match l.base {
                    Base::Section(section) => Base::Length(section),
                    _ => Base::Number,
                };
                return Ok(Val { value, base });
            }
            let base = match (op, &l.base, &r.base) {
                (BinOp::Add | BinOp::Sub, Base::Length(s), Base::Number)
                | (BinOp::Add, Base::Number, Base::Length(s)) => Some(Base::Length(s.clone())),
                (BinOp::Add, Base::Location, Base::Number)
                | (BinOp::Add, Base::Number, Base::Location)
                | (BinOp::Sub, Base::Location, Base::Number) => {
                    Some(if self.later { Base::Location } else { Base::Absolute })
                }
                (BinOp::Sub, Base::Number | Base::Length(_), Base::Location) => Some(Base::Number),
                _ => None,
            };
            if let Some(base) = base {
                return Ok(Val { value: bald_script_operators::eval::<false>(op, l.value, r.value)?, base });
            }
            let (l, mut r) = self.unify(located(l), located(r));
            let value = bald_script_operators::eval::<false>(op, l.value, r.value)?;
            if op.is_comparison() {
                return Ok(Val { value, base: Base::Number });
            }
            if l.base == r.base {
                r.base = self.number(0).base;
            }
            return Ok(Val { value, base: r.base });
        }
        let value = bald_script_operators::eval::<true>(op, l.value, r.value)?;
        let base = match op {
            BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor => match (l.base, r.base) {
                (
                    left @ (Base::Section(_)
                    | Base::Input(_)
                    | Base::DotSection(_)
                    | Base::FutureDot(_)
                    | Base::Offset(_)),
                    Base::Section(_) | Base::Input(_) | Base::DotSection(_) | Base::FutureDot(_) | Base::Offset(_),
                ) => {
                    if !self.data {
                        return Err("at least one side of the expression must be absolute".into());
                    }
                    left
                }
                (
                    section @ (Base::Section(_)
                    | Base::Input(_)
                    | Base::DotSection(_)
                    | Base::FutureDot(_)
                    | Base::Offset(_)),
                    _,
                )
                | (
                    _,
                    section @ (Base::Section(_)
                    | Base::Input(_)
                    | Base::DotSection(_)
                    | Base::FutureDot(_)
                    | Base::Offset(_)),
                ) => section,
                (forced @ (Base::ForcedAbsolute(_) | Base::ForcedInput(_) | Base::ForcedOffset(_)), _)
                | (_, forced @ (Base::ForcedAbsolute(_) | Base::ForcedInput(_) | Base::ForcedOffset(_))) => forced,
                _ => Base::Absolute,
            },
            // `ABSOLUTE(a) - ABSOLUTE(b)` is a number, as in GNU ld (gold PR 16389).
            BinOp::Sub if forced(&l.base) && forced(&r.base) => Base::Absolute,
            BinOp::Sub => match l.base {
                Base::ForcedAbsolute(s) => Base::Section(s),
                Base::ForcedInput(s) => Base::Input(s),
                Base::ForcedOffset(s) => Base::Offset(s),
                base if !matches!(
                    r.base,
                    Base::Section(_) | Base::Input(_) | Base::DotSection(_) | Base::FutureDot(_) | Base::Offset(_)
                ) =>
                {
                    base
                }
                _ => Base::Absolute,
            },
            _ => Base::Absolute,
        };
        let value = self.end_offset(value, &base);
        Ok(Val { value, base })
    }
    #[inline(never)]
    fn section_query(&mut self, query: SectionQuery, name: &bald_script_name::Name) -> Result<Val, Error> {
        let env = self.env;
        let address = matches!(query, SectionQuery::Addr | SectionQuery::LoadAddr);
        if !env.section_exists(name) && (address || name != "NEXT_SECTION") {
            if matches!(query, SectionQuery::SizeOf)
                && (env.lld() || bald_script_env::empty_backend_table(env, name.as_bytes()))
            {
                return Ok(self.number(0));
            }
            return Err(
                format!("undefined section `{name}' referenced in expression: no output section of that name").into()
            );
        }
        if self.dot_assignment
            && !self.lld
            && address
            && (!env.section_vma_processed(name) || self.section == Some(&env.section_identity(name)))
        {
            return Err("invalid assignment to location counter".into());
        }
        Ok(match query {
            SectionQuery::Addr => {
                if env.section(name).is_none() {
                    return Err(format!("ADDR({name}): no such output section (yet)").into());
                }
                let section = env.section_identity(name);
                Val { value: if self.lld { vma(self.env, &section) } else { 0 }, base: Base::Section(section) }
            }
            SectionQuery::LoadAddr => {
                if self.lld || env.section_has_at(name) {
                    self.from_dot = false;
                }
                Val {
                    value: env
                        .section_lma(name, self.section)
                        .ok_or_else(|| format!("LOADADDR({name}): no such output section (yet)"))?,
                    base: Base::Absolute,
                }
            }
            // The section's final size, even inside its own body, as in GNU
            // ld; LLD gave the size so far there (LLD #107064).
            SectionQuery::SizeOf => self.plain(env.section(name).map_or(0, |(_, size)| size)),
            SectionQuery::AlignOf => self.plain(env.section_align(name).unwrap_or(0)),
        })
    }
    #[inline(never)]
    fn symbol_value(&mut self, name: &bald_script_name::Name) -> Result<Val, Error> {
        let env = self.env;
        Ok(match env.symbol(name) {
            Some(value) => match if self.lld {
                env.symbol_provenance(name)
            } else if (self.dot_assignment || self.sane && self.section.is_none())
                && !self.command_line
                && !env.defined(name)
                && env.symbol_from_dot(name)
            {
                // GNU's forward `end = .;` keeps the preceding pass's value, without a section.
                self.later = self.dot_assignment;
                (None, if self.later { SymbolOrigin::Dot } else { SymbolOrigin::Ordinary })
            } else {
                let section = env.symbol_section(name);
                // GNU ld PR 32867: a location symbol stays an address in a section.
                let location = section.is_none() && self.section.is_some() && env.symbol_from_dot(name);
                (section, if location { SymbolOrigin::Dot } else { SymbolOrigin::Ordinary })
            } {
                (Some(section), origin) => Val {
                    value: if origin == SymbolOrigin::Offset {
                        if value == u64::MAX { offset_end(self.env, self.section, &section) } else { value }
                    } else if self.lld {
                        value
                    } else {
                        value.wrapping_sub(vma(self.env, &section))
                    },
                    base: match origin {
                        SymbolOrigin::Ordinary => Base::Section(section),
                        SymbolOrigin::Input => Base::Input(section),
                        SymbolOrigin::Dot if self.future_dot(&section, value) => Base::FutureDot(section),
                        SymbolOrigin::Dot => Base::DotSection(section),
                        SymbolOrigin::Offset => Base::Offset(section),
                    },
                },
                (None, SymbolOrigin::Dot) if !self.lld => Val { value, base: Base::Location },
                (None, _) => self.number(value),
            },
            None if env.defers(name) => self.plain(0),
            None => {
                return Err(Error::resolution(format!("undefined symbol `{name}` in a script expression")));
            }
        })
    }
    fn eval(&mut self, e: &Expr) -> Result<Val, Error> {
        self.eval_pending(e, false)
    }
    fn eval_pending(&mut self, e: &Expr, discard_alignment: bool) -> Result<Val, Error> {
        let env = self.env;
        Ok(match e {
            Expr::DataSegmentAlign(a, b) | Expr::DataSegmentRelroEnd(a, b) if !self.lld && self.section.is_some() => {
                self.eval(a)?;
                self.eval(b)?;
                self.invalid = true;
                self.number(0)
            }
            Expr::Neg(a) => {
                let v = self.eval(a)?;
                let v = if self.lld { self.make_abs(v) } else { located(v) };
                Val { value: v.value.wrapping_neg(), ..v }
            }
            Expr::Not(a) => {
                let v = self.eval(a)?;
                let v = if self.lld { self.make_abs(v) } else { located(v) };
                Val { value: !v.value, ..v }
            }
            Expr::LogicalNot(a) => {
                let v = self.eval(a)?;
                let v = if self.lld { self.make_abs(v) } else { located(v) };
                Val { value: (v.value == 0).into(), ..v }
            }
            Expr::Bin(op, a, b) => {
                let l = self.eval(a)?;
                self.binary_right(*op, l, b)?
            }
            Expr::Chain(first, rest) => {
                let mut l = self.eval(first)?;
                for (op, b) in rest {
                    l = self.binary_right(*op, l, b)?;
                }
                l
            }
            Expr::Cond(c, a, b) => {
                let condition = match self.conditions.and_then(|known| known(c)) {
                    Some(value) => value,
                    None => self.scalar_expr(c)? != 0,
                };
                self.eval_pending(if condition { a } else { b }, discard_alignment)?
            }
            Expr::Align(None, a) if self.command_line => {
                self.eval(a)?;
                self.command_line_zero()
            }
            Expr::Align(None, a) => {
                let a = self.eval(a)?;
                let value = align_n(env.align_dot(), alignment(a.value, self.lld)?);
                if self.lld { self.number(value) } else { self.rel_from_abs(value) }
            }
            Expr::Align(Some(v), a) => {
                let (v, a) = (self.eval_pending(v, self.lld)?, self.eval(a)?);
                if self.lld {
                    let align = alignment(a.value, true)?;
                    let value = if discard_alignment { v.value } else { align_n(v.value, align) };
                    let value = if discard_alignment { value } else { self.end_offset(value, &v.base) };
                    Val { value, base: v.base }
                } else {
                    let (v, a) = self.unify(v, a);
                    Val { value: align_n(v.value, a.value), base: a.base }
                }
            }
            Expr::Max(a, b) | Expr::Min(a, b) => {
                let (l, r) = (self.eval(a)?, self.eval(b)?);
                let (l, r) = if self.lld { (self.make_abs(l), self.make_abs(r)) } else { self.unify(l, r) };
                let value = if matches!(e, Expr::Max(..)) { l.value.max(r.value) } else { l.value.min(r.value) };
                Val { value, base: r.base }
            }
            Expr::Absolute(a) => {
                let v = self.eval_pending(a, self.lld && discard_alignment)?;
                if self.lld {
                    self.from_dot = false;
                    Val {
                        value: v.value,
                        base: match v.base {
                            Base::Offset(s) | Base::ForcedOffset(s) => Base::ForcedOffset(s),
                            Base::Input(s) | Base::ForcedInput(s) => Base::ForcedInput(s),
                            Base::Section(s) | Base::DotSection(s) | Base::ForcedAbsolute(s) => Base::ForcedAbsolute(s),
                            Base::Number | Base::Absolute | Base::Location | Base::Length(_) | Base::FutureDot(_) => {
                                Base::Absolute
                            }
                        },
                    }
                } else {
                    self.make_abs(v)
                }
            }
            Expr::Log2Ceil(a) => {
                let v = self.scalar_expr(a)?;
                self.plain(match v {
                    0 | 1 => 0,
                    v => u64::from(64 - (v - 1).leading_zeros()),
                })
            }
            Expr::SegmentStart(_, d) if self.lld => self.eval(d)?,
            Expr::SegmentStart(name, d) => {
                let d = match env.segment_start(name) {
                    Some(start) => start,
                    None => self.eval(d)?.value,
                };
                self.rel_from_abs(d)
            }
            Expr::DataSegmentEnd(_) if self.lld => self.number(env.dot()),
            Expr::DataSegmentEnd(e) => {
                let value = self.eval(e)?;
                if self.section.is_some() {
                    self.invalid = true;
                    self.number(0)
                } else {
                    value
                }
            }
            Expr::Assert(cond, msg) => {
                let v = self.eval(cond)?;
                if v.value == 0 && env.note_assert(msg) {
                    return Err(bald_error::message_bytes(
                        bald_error_core::ErrorKind::InvalidInput,
                        "",
                        msg.as_bytes(),
                    )
                    .into());
                }
                if self.lld { self.number(env.dot()) } else { v }
            }
            Expr::Num(n) => self.number(*n),
            Expr::CommandLine(expression) => {
                let prior = (self.sane, self.command_line);
                self.sane = true;
                self.command_line = true;
                let value = self.eval(expression)?;
                (self.sane, self.command_line) = prior;
                value
            }
            Expr::Dot if self.command_line => self.command_line_zero(),
            Expr::Dot => {
                if self.lld && self.data {
                    return Err("unable to get location counter value".into());
                }
                self.rel_from_abs(env.dot())
            }
            Expr::Sym(name) => return self.symbol_value(name),
            Expr::Addr(name) => return self.section_query(SectionQuery::Addr, name),
            Expr::LoadAddr(name) => return self.section_query(SectionQuery::LoadAddr, name),
            Expr::SizeOf(name) => return self.section_query(SectionQuery::SizeOf, name),
            Expr::AlignOf(name) => return self.section_query(SectionQuery::AlignOf, name),
            Expr::Origin(name) => {
                let origin = env
                    .region_origin(name.as_bytes())
                    .ok_or_else(|| format!("ORIGIN({name}): no such memory region"))?;
                if self.lld { self.number(origin) } else { self.rel_from_abs(origin) }
            }
            Expr::Length(name) => self.plain(
                env.region_length(name.as_bytes()).ok_or_else(|| format!("LENGTH({name}): no such memory region"))?,
            ),
            Expr::SizeOfHeaders => {
                env.note_headers_read();
                self.plain(env.headers_size())
            }
            Expr::Defined(name) => self.plain(env.defined(name).into()),
            Expr::Constant(ConstantKind::MaxPageSize) => self.plain(env.max_page_size()),
            Expr::Constant(ConstantKind::CommonPageSize) if env.lld() => {
                self.plain(env.common_page_size().min(env.max_page_size()))
            }
            Expr::Constant(ConstantKind::CommonPageSize) => self.plain(env.common_page_size()),
            Expr::DataSegmentAlign(max, common) => {
                let max = eval_absolute(max, env)?.max(1);
                eval_absolute(common, env)?;
                let (relro, adjustment) = (env.relro_enabled(), env.relro_adjustment());
                let value = data_segment_base(env.dot(), max, self.lld, relro, adjustment);
                env.note_data_segment(value, max);
                Val { value, base: Base::Absolute }
            }
            Expr::DataSegmentRelroEnd(off, exp) => {
                let (off, exp) = (eval_absolute(off, env)?, eval_absolute(exp, env)?);
                Val { value: bald_script_env::values::relro_end(env, off, exp), base: Base::Absolute }
            }
        })
    }
}
fn evaluate_with<const DOT: bool>(
    e: &Expr,
    env: &dyn Env,
    section: Option<&SectionRef>,
) -> Result<(u64, SymbolSection), Error> {
    let mut evaluator = Evaluator::new(env, section);
    evaluator.dot_assignment = DOT;
    let v = evaluator.eval(e)?;
    let v = if evaluator.later || DOT && matches!(v.base, Base::Length(_)) { located(v) } else { v };
    if evaluator.invalid {
        let Some(name) = env.assignment_name() else {
            return Ok((0, SymbolSection::Absolute));
        };
        return Ok((
            env.symbol(name).unwrap_or(0),
            env.symbol_section(name).map_or(SymbolSection::Absolute, SymbolSection::Section),
        ));
    }
    let value = evaluator.absolute(&v);
    let symbol_section = match (v.base, section) {
        (Base::DotSection(s) | Base::FutureDot(s), _) => SymbolSection::BodyDot(s),
        (Base::Offset(s), _) => SymbolSection::DotIn(s),
        (Base::Section(s) | Base::Length(s), _) => SymbolSection::Section(s),
        (Base::Input(s), _) => SymbolSection::Input(s),
        (Base::Number, Some(s)) => SymbolSection::Section(s.clone()),
        (Base::Absolute, _) | (Base::Number, None) if evaluator.from_dot => SymbolSection::Dot,
        _ => SymbolSection::Absolute,
    };
    Ok((value, symbol_section))
}
pub fn eval_in(e: &Expr, env: &dyn Env, section: Option<&str>) -> bald_error_core::Result<(u64, SymbolSection)> {
    eval_in_section(e, env, section.map(|name| env.section_identity(name.as_bytes())).as_ref())
}
pub fn eval_in_section(
    e: &Expr,
    env: &dyn Env,
    section: Option<&SectionRef>,
) -> bald_error_core::Result<(u64, SymbolSection)> {
    evaluate_with::<false>(e, env, section).map_err(malformed)
}
/// GNU LOADADDR makes its AT result absolute in the caller's scope;
/// arithmetic that already produced a plain number receives no VMA.
pub fn eval_load_query<const TRUTH: bool>(
    e: &Expr,
    env: &dyn Env,
    scope: Option<&SectionRef>,
    known: Option<Conditions<'_>>,
) -> bald_error_core::Result<u64> {
    let mut evaluator = Evaluator::new(env, scope);
    evaluator.conditions = known;
    if TRUTH {
        return evaluator.scalar_expr(e).map(|value| u64::from(value != 0)).map_err(malformed);
    }
    let value = evaluator.eval(e).map_err(malformed)?;
    Ok(evaluator.make_abs(value).value)
}
pub(crate) fn eval_absolute(e: &Expr, env: &dyn Env) -> Result<u64, Error> {
    let mut evaluator = Evaluator::new(env, None);
    let v = evaluator.eval(e)?;
    Ok(evaluator.absolute(&v))
}
pub fn eval_data(e: &Expr, env: &dyn Env) -> bald_error_core::Result<u64> {
    let mut evaluator = Evaluator::new(env, None);
    evaluator.data = true;
    let v = evaluator.eval(e).map_err(malformed)?;
    Ok(evaluator.absolute(&v))
}
pub fn eval_dot(
    e: &Expr,
    env: &dyn Env,
    section: Option<&SectionRef>,
) -> bald_error_core::Result<(u64, SymbolSection)> {
    evaluate_with::<true>(e, env, section).map_err(malformed)
}
