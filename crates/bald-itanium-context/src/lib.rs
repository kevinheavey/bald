//! LLVM template levels, synthetic parameters, constraint identities, and what names mean.
use bald_failure::Failure;
use bald_itanium_demangle_ast::{Id, Kind, Numbered, StaticName, Text, Tree};
use std::collections::HashSet;
/// The most bytes read again where an attempt cannot be remembered.
const MAX_REREAD: usize = 1 << 26;
/// Where a conversion operator's `T_` was found not to own the template
/// arguments after it. They are then read again as the operator's own, so
/// without this, nested ones would double the work at each level.
#[derive(Default)]
pub struct Attempts {
    failed: HashSet<State>,
    /// Substitutions read so far. What they name depends on the way here.
    pub lookups: usize,
    reread: usize,
}
/// What an attempt depends on: the position, whether it is in an expression,
/// and whether a constructor there would have a name.
type State = (usize, bool, bool);
impl Attempts {
    /// The attempt and the lookups before it, or `None` if it is known to fail.
    pub fn start(&self, state: State) -> Option<(State, usize)> {
        (!self.failed.contains(&state)).then_some((state, self.lookups))
    }
    /// Remember a failure that would happen again; give up on the name after
    /// too much work on others.
    pub fn failed(&mut self, attempt: Option<(State, usize)>, work: usize, exhausted: bool) -> Result<(), Failure> {
        let Some((state, lookups)) = attempt else { return Ok(()) };
        if lookups == self.lookups && !exhausted {
            self.failed.insert(state);
        } else {
            self.reread += work;
        }
        (self.reread <= MAX_REREAD).then_some(()).ok_or(Failure::Malformed)
    }
}
#[derive(Default)]
pub struct Context {
    pub attempts: Attempts,
    pub levels: Vec<Option<Vec<Id>>>,
    pub lambda: Option<usize>,
    pub incomplete: bool,
    pub forward: bool,
    pub forward_refs: Vec<Id>,
    synthetic: [u32; 3],
}
impl Context {
    pub fn tag(&mut self) {
        self.levels.clear();
        self.levels.push(Some(Vec::new()));
    }
    pub fn push(&mut self, tree: &mut Tree<'_>, mut id: Id) {
        if tree.kind(id) == Kind::TemplateArgList {
            id = tree.add(Kind::ParameterPack, Some(id), None);
        }
        if let Some(Some(params)) = self.levels.first_mut() {
            params.push(id);
        }
    }
    #[expect(clippy::wildcard_enum_match_arm)]
    pub fn synthetic(&mut self, tree: &mut Tree<'_>, kind: Kind, register: bool) -> Id {
        let (slot, prefix) = match kind {
            Kind::TemplateTypeParm => (0, "$T"),
            Kind::TemplateNonTypeParm => (1, "$N"),
            _ => (2, "$TT"),
        };
        let index = self.synthetic[slot];
        self.synthetic[slot] += 1;
        let id = tree.numbered(Numbered::SyntheticParam, i64::from(index));
        tree.node_mut(id).text = Text::Static(prefix);
        if register && let Some(Some(params)) = self.levels.last_mut() {
            params.push(id);
        }
        id
    }
    pub fn resolve_forward(&self, tree: &mut Tree<'_>, begin: usize) -> Result<(), Failure> {
        for &id in &self.forward_refs[begin..] {
            let index = usize::try_from(tree.node(id).num).map_err(|_| Failure::DoesNotFit)?;
            let arg = *self
                .levels
                .first()
                .ok_or(Failure::Malformed)?
                .as_ref()
                .ok_or(Failure::Malformed)?
                .get(index)
                .ok_or(Failure::Malformed)?;
            if arg == id {
                return Err(Failure::Malformed);
            }
            *tree.node_mut(id) = *tree.node(arg);
        }
        Ok(())
    }
    pub fn resolve(&mut self, tree: &mut Tree<'_>, start: usize, end: usize, level: usize, index: usize) -> Option<Id> {
        if self.incomplete {
            return Some(tree.name_from(start, end - start - 1));
        }
        if self.forward && level == 0 {
            let id = tree.numbered(Numbered::TemplateParam, index as i64);
            self.forward_refs.push(id);
            return Some(id);
        }
        if let Some(Some(params)) = self.levels.get(level)
            && let Some(&id) = params.get(index)
        {
            return Some(id);
        }
        if self.lambda == Some(level) && level <= self.levels.len() {
            if level == self.levels.len() {
                self.levels.push(None);
            }
            return Some(tree.static_name(StaticName::Name, "auto"));
        }
        None
    }
}

/// Decode the numbered substitution after `S`, including its underscore.
pub fn substitution_number(input: &[u8]) -> Option<(usize, usize)> {
    if input.first() == Some(&b'_') {
        return Some((0, 1));
    }
    let mut value = 0usize;
    for (at, &b) in input.iter().enumerate() {
        if b == b'_' {
            return Some((value.checked_add(1)?, at + 1));
        }
        let digit = match b {
            b'0'..=b'9' => b - b'0',
            b'A'..=b'Z' => b - b'A' + 10,
            _ => return None,
        };
        value = value.checked_mul(36)?.checked_add(usize::from(digit))?;
    }
    None
}

/// Decimal grammar number, including libiberty's optional negative sign.
#[inline]
pub fn number(input: &[u8], pos: &mut usize) -> Option<i64> {
    let negative = input.get(*pos) == Some(&b'n');
    *pos += usize::from(negative);
    let mut value = 0i64;
    while let Some(&digit) = input.get(*pos).filter(|c| c.is_ascii_digit()) {
        value = value * 10 + i64::from(digit - b'0');
        *pos += 1;
        if value > i64::from(i32::MAX) {
            return None;
        }
    }
    Some(if negative { -value } else { value })
}
/// Whether the encoding of a function with this name starts with a return type.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn has_return_type(tree: &Tree<'_>, id: Id, llvm: bool) -> bool {
    match tree.kind(id) {
        Kind::LocalName => tree.right(id).is_some_and(|r| has_return_type(tree, r, llvm)),
        Kind::Template => tree.left(id).is_some_and(|l| !is_ctor_dtor_or_conversion(tree, l, llvm)),
        kind if kind.is_function_qualifier() => tree.left(id).is_some_and(|l| has_return_type(tree, l, llvm)),
        _ => false,
    }
}
#[expect(clippy::wildcard_enum_match_arm)]
fn is_ctor_dtor_or_conversion(tree: &Tree<'_>, id: Id, llvm: bool) -> bool {
    let named = |n: Option<Id>| n.is_some_and(|n| is_ctor_dtor_or_conversion(tree, n, llvm));
    match tree.kind(id) {
        Kind::QualName | Kind::LocalName => named(tree.right(id)),
        Kind::TaggedName | Kind::ModuleEntity if llvm => named(tree.left(id)),
        kind => matches!(kind, Kind::Ctor | Kind::Dtor | Kind::Conversion),
    }
}
/// What LLVM calls a constructor in the scope `id`.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn base_name(tree: &mut Tree<'_>, mut id: Id) -> Option<Id> {
    loop {
        match tree.kind(id) {
            Kind::QualName => id = tree.right(id)?,
            Kind::Template | Kind::TaggedName | Kind::ModuleEntity | Kind::Friend => id = tree.left(id)?,
            Kind::Name => return Some(id),
            Kind::SubStd => {
                let Text::Static(text) = tree.node(id).text else { return None };
                return Some(tree.static_name(StaticName::Name, text.rsplit("::").next()?));
            }
            _ => return None,
        }
    }
}
/// The length of a discriminator as LLVM reads it: `_<digit>`, `__<digits>_`,
/// or digits up to the end of the name. Anything else is no discriminator,
/// such as the `_` that ends the name of a reference temporary.
fn llvm_discriminator(rest: &[u8]) -> usize {
    let digits = |from: usize| rest[from..].iter().take_while(|c| c.is_ascii_digit()).count();
    match rest {
        [b'_', b'0'..=b'9', ..] => 2,
        [b'_', b'_', ..] if rest.get(2 + digits(2)) == Some(&b'_') => 3 + digits(2),
        _ if digits(0) == rest.len() => rest.len(),
        _ => 0,
    }
}
/// A local-name discriminator.
pub fn discriminator(input: &[u8], pos: &mut usize, llvm: bool) -> Result<(), Failure> {
    if llvm {
        *pos += input.get(*pos..).map_or(0, llvm_discriminator);
        return Ok(());
    }
    if input.get(*pos) != Some(&b'_') {
        return Ok(());
    }
    *pos += 1;
    let double = input.get(*pos) == Some(&b'_');
    *pos += usize::from(double);
    let value = number(input, pos).ok_or(Failure::Malformed)?;
    if value < 0 {
        return Err(Failure::Malformed);
    }
    if double && value >= 10 {
        if input.get(*pos) != Some(&b'_') {
            return Err(Failure::Malformed);
        }
        *pos += 1;
    }
    Ok(())
}

/// Read a length-prefixed identifier's bytes and canonical anonymous namespace.
#[inline]
pub fn identifier(tree: &mut Tree<'_>, pos: &mut usize, len: usize) -> Option<Id> {
    let start = *pos;
    let Some(name) = tree.input.get(start..start.checked_add(len)?) else {
        *pos = tree.input.len();
        return None;
    };
    *pos += len;
    if len >= 10 && name.starts_with(b"_GLOBAL_") && matches!(name[8], b'.' | b'_' | b'$') && name[9] == b'N' {
        return Some(tree.static_name(StaticName::Name, "(anonymous namespace)"));
    }
    Some(tree.name_from(start, len))
}
/// The ABI's underscore-terminated index, biased by one except for `_`.
#[inline]
pub fn compact_number(input: &[u8], pos: &mut usize) -> Option<i64> {
    let value = match input.get(*pos) {
        Some(b'_') => 0,
        Some(b'n') => return None,
        _ => number(input, pos)?.checked_add(1)?,
    };
    if value < 0 || input.get(*pos) != Some(&b'_') {
        return None;
    }
    *pos += 1;
    Some(value)
}

/// LLVM excludes expression-only operator codes from unqualified names.
#[inline]
pub fn nameable_operator(code: [u8; 2]) -> bool {
    !matches!(&code, b"dt" | b"ds" | b"st" | b"sz" | b"at" | b"az" | b"tr" | b"tw" | b"sc" | b"dc" | b"cc" | b"rc")
}
