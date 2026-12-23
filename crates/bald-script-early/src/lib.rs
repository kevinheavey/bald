//! The references diagnose assignment arithmetic before final placement.
//! This pass leaves unknown object/region values deferred and only propagates
//! arithmetic diagnostics. It runs only for scripts containing division.
pub mod defaults;
use bald_script_env::{BaseEnv, SectionRef};
use bald_script_expr::{
    Assign, AssignId, Expr,
    eval::{SymbolSection, eval_in_section},
};
use bald_script_operators::BinOp;
use bald_script_sections::{Command, SecCommand};
use std::cell::{Cell, RefCell};

/// A literal nonzero divisor cannot acquire an early zero diagnostic.
#[expect(clippy::wildcard_enum_match_arm)]
fn needs_check(expr: &Expr) -> bool {
    expr.any(&|node| match node {
        Expr::Bin(BinOp::Div | BinOp::Mod, _, divisor) => !matches!(divisor.as_ref(), Expr::Num(value) if *value != 0),
        Expr::Chain(_, tail) => tail.iter().any(|(op, divisor)| {
            matches!(op, BinOp::Div | BinOp::Mod) && !matches!(divisor, Expr::Num(value) if *value != 0)
        }),
        _ => false,
    })
}

/// Ignore arithmetic whose divisors are already proven nonzero literals.
pub fn script_needs_check(sections: &bald_script_sections::Sections) -> bool {
    sections.commands().iter().any(|command| match command {
        Command::Assign(assignment) => needs_check(&assignment.expr),
        Command::Output(output) => output
            .body
            .iter()
            .any(|command| matches!(command, SecCommand::Assign(assignment) if needs_check(&assignment.expr))),
        Command::Discard(_) | Command::Assert(..) => false,
    })
}

/// Link-time values unavailable to the grammar parser.
pub trait Inputs {
    fn symbol(&self, name: &[u8], body: bool) -> Option<u64>;
    fn defined(&self, name: &[u8]) -> bool;
    fn defined_at(&self, name: &[u8], _assignment: &Assign) -> bool {
        self.defined(name)
    }
    fn observed_defined(&self, _name: &[u8], _assignment: AssignId) -> Option<bool> {
        None
    }
    fn max_page_size(&self) -> u64;
    fn common_page_size(&self) -> u64;
    fn relocatable(&self) -> bool {
        false
    }
    fn input_section(&self, _name: &[u8]) -> Option<(usize, usize)> {
        None
    }
}

pub fn check(
    sections: &bald_script_sections::Sections,
    lld: bool,
    used: &dyn Fn(&Assign) -> bool,
    inputs: Option<&dyn Inputs>,
) -> Result<(), bald_error::Diagnostic> {
    let assignments = || {
        sections
            .commands()
            .iter()
            .flat_map(|command| {
                let (top, body) = match command {
                    Command::Assign(assignment) => (Some((assignment, false)), &[][..]),
                    Command::Output(output) => (None, output.body.as_slice()),
                    Command::Discard(_) | Command::Assert(..) => (None, &[][..]),
                };
                top.into_iter().chain(body.iter().filter_map(|command| match command {
                    SecCommand::Assign(assignment) => Some((assignment, true)),
                    SecCommand::Input(_) | SecCommand::Data(_) | SecCommand::Fill(_) => None,
                }))
            })
            .filter(|(assignment, _)| used(assignment) && (!assignment.provide || lld))
    };
    if !assignments().any(|(assignment, _)| needs_check(&assignment.expr)) {
        return Ok(());
    }
    let assignments: Vec<_> = assignments().collect();
    let mut by_name: Vec<_> = (0..assignments.len()).collect();
    by_name.sort_unstable_by_key(|&index| (assignments[index].0.name.as_bytes(), index));
    let variants = if lld { &[(true, 0), (false, 0), (true, 1), (false, 1)][..] } else { &[(false, 0)] };
    let environments: Vec<_> = variants
        .iter()
        .map(|&(zero_symbols, section_address)| Early {
            sections,
            section_address,
            zero_symbols,
            assignments: &assignments,
            by_name: &by_name,
            cursor: Cell::new(0),
            lld,
            inputs,
            stack: RefCell::new(Vec::new()),
            settled: RefCell::new(vec![None; assignments.len()]),
            cyclic_reads: Cell::new(0),
            seen: Cell::default(),
        })
        .collect();
    for (cursor, (assignment, _)) in assignments.iter().enumerate() {
        if !needs_check(&assignment.expr) {
            continue;
        }
        for env in &environments {
            env.cursor.set(cursor);
            env.seen.take();
            if let Err(error) = env.evaluate(&assignment.expr) {
                let seen = env.seen.get();
                // Only counter assignments wait for placement. Named assignments
                // retain early arithmetic diagnostics in both frontend dialects.
                if !(assignment.is_dot() && seen.place)
                    && !seen.unavailable
                    && seen.unknown_sections == 0
                    && bald_error::caused_by::<bald_script_operators::DivisionByZero>(&error)
                {
                    return Err(error.to_string().into());
                }
            }
        }
    }
    Ok(())
}

/// What an evaluation read, besides the value it gave.
#[derive(Clone, Copy, Default)]
struct Seen {
    place: bool,
    dot: bool,
    unavailable: bool,
    /// A cycle cut the evaluation short, so it depends on where it began.
    cyclic: bool,
    unknown_sections: u32,
    /// Identities that were read with no unknown section to resolve. They
    /// resolve one that the reader of this symbol has.
    known_sections: u32,
    /// The latest. Two different ones make the result unavailable.
    input_section: Option<(usize, usize)>,
}

#[derive(Clone, Copy)]
struct Settled {
    value: Option<u64>,
    sectioned: bool,
    seen: Seen,
}

/// Nested reads before the other assignments are settled in order, which
/// keeps the call stack small.
const NESTED: usize = 256;
/// Results in a cycle are not kept. Give up the early diagnostic after this many.
const CYCLIC_READS: u32 = 1 << 20;

struct Early<'a> {
    sections: &'a bald_script_sections::Sections,
    assignments: &'a [(&'a Assign, bool)],
    /// Indices of `assignments` by name, then position.
    by_name: &'a [usize],
    cursor: Cell<usize>,
    lld: bool,
    inputs: Option<&'a dyn Inputs>,
    zero_symbols: bool,
    section_address: u64,
    stack: RefCell<Vec<usize>>,
    settled: RefCell<Vec<Option<Settled>>>,
    cyclic_reads: Cell<u32>,
    seen: Cell<Seen>,
}
impl Early<'_> {
    fn evaluate(&self, expr: &Expr) -> bald_error_core::Result<(u64, SymbolSection)> {
        let body = self.assignments[self.cursor.get()].1;
        eval_in_section(expr, self, body.then_some(&SectionRef::Undefined))
    }
    fn note(&self, update: impl FnOnce(&mut Seen)) {
        let mut seen = self.seen.get();
        update(&mut seen);
        self.seen.set(seen);
    }
    fn unavailable(&self) {
        self.note(|seen| seen.unavailable = true);
    }
    /// The last assignment of `name` before the cursor, or else the first.
    fn assigned(&self, name: &[u8]) -> Option<usize> {
        let named = |index: &usize| self.assignments[*index].0.name == name;
        let next = self
            .by_name
            .partition_point(|&index| (self.assignments[index].0.name.as_bytes(), index) < (name, self.cursor.get()));
        let prior = next.checked_sub(1).map(|at| self.by_name[at]).filter(named);
        prior.or_else(|| self.by_name.get(next).copied().filter(named))
    }
    fn settle(&self, index: usize) -> Settled {
        if let Some(settled) = self.settled.borrow()[index] {
            return settled;
        }
        if self.cyclic_reads.get() >= CYCLIC_READS {
            let seen = Seen { unavailable: true, cyclic: true, ..Seen::default() };
            return Settled { value: None, sectioned: false, seen };
        }
        let depth = self.stack.borrow().len();
        self.stack.borrow_mut().push(index);
        if depth == NESTED {
            let later = if self.lld { index } else { self.assignments.len() };
            for other in (0..index).chain((index..later).skip(1).rev()) {
                if !self.stack.borrow().contains(&other) {
                    self.settle(other);
                }
            }
        }
        let cursor = self.cursor.replace(index);
        let outer = self.seen.take();
        let evaluated = self.evaluate(&self.assignments[index].0.expr).ok();
        let seen = self.seen.replace(outer);
        self.cursor.set(cursor);
        self.stack.borrow_mut().pop();
        let sectioned = evaluated.as_ref().is_some_and(|v| v.1 != SymbolSection::Absolute);
        let value = evaluated.map(|value| value.0);
        // ld.lld's addSymbol gives a symbol with a section 0 before layout and
        // an absolute one its value (`SIZEOF(.text) + 1` is 1). Its `.` has a
        // section even at the top level and under ABSOLUTE.
        let value = if self.zero_symbols && (sectioned || seen.dot) { value.map(|_| 0) } else { value };
        let settled = Settled { value, sectioned, seen };
        if seen.cyclic {
            self.cyclic_reads.set(self.cyclic_reads.get() + 1);
        } else {
            self.settled.borrow_mut()[index] = Some(settled);
        }
        settled
    }
}
impl BaseEnv for Early<'_> {
    /// Command-line segment bases reach the script after parsing. The parse
    /// check cannot see them; the link-time check reads them as layout does.
    fn segment_start(&self, name: &str) -> Option<u64> {
        if self.inputs.is_none() {
            self.unavailable();
            return None;
        }
        self.sections.overrides().segment(name)
    }
    fn lld(&self) -> bool {
        self.lld
    }
    /// Location symbols (GNU ld PR 32867), as layout reads them. The body
    /// scope here has address zero, so values do not change.
    fn symbol_from_dot(&self, name: &[u8]) -> bool {
        !self.lld && bald_script_locations::is_location(self.sections, name)
    }
    fn dot(&self) -> u64 {
        self.note(|seen| (seen.place, seen.dot) = (true, true));
        0
    }
    /// GNU's first pass leaves one-operand `ALIGN` unevaluated, so it
    /// cannot prove a divisor zero there, unlike `.` or `ALIGN(., n)`.
    fn align_dot(&self) -> u64 {
        if !self.lld {
            self.unavailable();
        }
        self.dot()
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        let Some(index) = self.assigned(name) else {
            let inputs = self.inputs?;
            let value = inputs.symbol(name, self.assignments[self.cursor.get()].1)?;
            // GNU must resolve absolute bases before combining distinct
            // input sections; their provisional offsets cannot prove zero.
            if !self.lld
                && !inputs.relocatable()
                && let Some(section) = inputs.input_section(name)
            {
                self.note(|seen| {
                    seen.unavailable |= seen.input_section.is_some_and(|first| first != section);
                    seen.input_section = Some(section);
                });
            }
            return Some(value);
        };
        if index >= self.cursor.get() && self.lld {
            return Some(0);
        }
        if self.stack.borrow().contains(&index) {
            self.note(|seen| seen.cyclic = true);
            return None;
        }
        let Settled { value, sectioned, seen: read } = self.settle(index);
        // GNU ld has not yet run a later assignment that depends on placement
        // (or is section-relative), so the symbol is undefined and proves no zero.
        let relative = self.assignments[index].1 && sectioned;
        let later = !self.lld && index >= self.cursor.get() && (read.place || relative);
        self.note(|seen| {
            seen.place |= read.place;
            seen.dot |= read.dot;
            seen.cyclic |= read.cyclic;
            seen.unavailable |= read.unavailable
                || later
                || seen.input_section.zip(read.input_section).is_some_and(|(first, second)| first != second);
            seen.input_section = read.input_section.or(seen.input_section);
            let unresolved = read.known_sections.saturating_sub(seen.unknown_sections);
            seen.known_sections = seen.known_sections.saturating_add(unresolved);
            seen.unknown_sections =
                seen.unknown_sections.saturating_sub(read.known_sections).saturating_add(read.unknown_sections);
        });
        value
    }
    fn section(&self, _name: &[u8]) -> Option<(u64, u64)> {
        let body = self.assignments[self.cursor.get()].1;
        let unknown = !self.lld && !(body && self.inputs.is_some_and(Inputs::relocatable));
        self.note(|seen| {
            seen.place = true;
            seen.unknown_sections = seen.unknown_sections.saturating_add(unknown.into());
        });
        Some((self.section_address, 0))
    }
    fn section_identity(&self, name: &[u8]) -> SectionRef {
        if !self.lld {
            self.note(|seen| match seen.unknown_sections.checked_sub(1) {
                Some(left) => seen.unknown_sections = left,
                None => seen.known_sections = seen.known_sections.saturating_add(1),
            });
        }
        name.into()
    }
    fn section_ref(&self, section: &SectionRef) -> Option<(u64, u64)> {
        if !self.lld && !matches!(section, SectionRef::Undefined) {
            self.unavailable();
        }
        Some((if matches!(section, SectionRef::Undefined) { 0 } else { self.section_address }, 0))
    }
    fn section_exists(&self, _name: &[u8]) -> bool {
        true
    }
    fn section_align(&self, _name: &[u8]) -> Option<u64> {
        if !self.lld {
            self.unavailable();
        }
        Some(1)
    }
    fn headers_size(&self) -> u64 {
        if !self.lld {
            self.unavailable();
        }
        0
    }
    fn max_page_size(&self) -> u64 {
        match self.inputs {
            Some(inputs) => inputs.max_page_size(),
            None => {
                self.unavailable();
                0
            }
        }
    }
    fn common_page_size(&self) -> u64 {
        match self.inputs {
            Some(inputs) => inputs.common_page_size(),
            None => {
                self.unavailable();
                0
            }
        }
    }
    fn defined(&self, name: &[u8]) -> bool {
        if self.sections.cli_defined.contains(self.sections.lld, name) {
            return true;
        }
        if let Some(value) =
            self.inputs.and_then(|inputs| inputs.observed_defined(name, self.assignments[self.cursor.get()].0.id))
        {
            return value;
        }
        if self.inputs.is_none() {
            self.unavailable();
        }
        self.sections.cli_defined.contains(self.lld, name)
            || self.assigned(name).is_some_and(|index| index < self.cursor.get())
            || self.inputs.is_some_and(|inputs| inputs.defined_at(name, self.assignments[self.cursor.get()].0))
    }
}

/// The phase-specific question an ordered input observation answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum FactKind {
    Defined,
    Reference,
    Provide,
    /// An unconditional assignment becomes a definition at this input boundary.
    Assignment,
    Default {
        command: usize,
        phase: DefaultPhase,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DefaultPhase {
    Before,
    After,
}
/// One typed input observation before an assignment is processed.
/// Published observations are ordered by kind, assignment, and name.
#[derive(Clone, Debug)]
pub struct Defined {
    pub kind: FactKind,
    pub boundary: usize,
    pub assignment: Option<bald_script_expr::AssignId>,
    pub name: Vec<u8>,
    pub value: bool,
}

/// Only sorted facts may be searched or used as the initial observation prefix.
/// Changes to a key require consuming the collection and publishing it again.
///
/// ```compile_fail,E0308
/// use bald_script_early::{Defined, Observations};
/// fn unsorted(rows: Vec<Defined>) {
///     Observations::new(Some(Box::new(rows)));
/// }
/// ```
///
/// ```compile_fail,E0596
/// use bald_script_early::SortedFacts;
/// fn reorder(mut facts: SortedFacts) {
///     facts.reverse();
/// }
/// ```
#[derive(Clone, Debug)]
pub struct SortedFacts(Vec<Defined>);

impl SortedFacts {
    pub fn new(mut facts: Vec<Defined>) -> Self {
        facts.sort_unstable_by(|a, b| {
            a.kind.cmp(&b.kind).then_with(|| a.assignment.cmp(&b.assignment)).then_with(|| a.name.cmp(&b.name))
        });
        Self(facts)
    }

    pub fn into_vec(self) -> Vec<Defined> {
        self.0
    }

    /// Data commands capture DEFINED operands before switching to previous-pass symbols.
    /// All rows share a kind and assignment, so the name alone determines their order.
    pub fn for_expression(expr: &Expr, id: AssignId, defined: impl Fn(&[u8]) -> bool) -> Self {
        let facts = RefCell::new(Vec::new());
        expr.any(&|node| {
            if let Expr::Defined(name) = node {
                facts.borrow_mut().push(Defined {
                    kind: FactKind::Defined,
                    boundary: 0,
                    assignment: Some(id),
                    name: name.as_bytes().to_vec(),
                    value: defined(name.as_bytes()),
                });
            }
            false
        });
        let mut facts = facts.into_inner();
        facts.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        facts.dedup_by(|a, b| a.name == b.name);
        Self(facts)
    }

    /// Native arrival ranks may change readiness boundaries, which are outside the search key.
    pub fn readiness_boundaries_mut(&mut self) -> impl Iterator<Item = &mut usize> {
        self.0.iter_mut().filter(|f| f.kind == FactKind::Assignment && f.assignment.is_some()).map(|f| &mut f.boundary)
    }
}

impl std::ops::Deref for SortedFacts {
    type Target = [Defined];
    fn deref(&self) -> &[Defined] {
        &self.0
    }
}

impl<'a> IntoIterator for &'a SortedFacts {
    type Item = &'a Defined;
    type IntoIter = std::slice::Iter<'a, Defined>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[inline]
pub fn observed_defined(facts: &SortedFacts, assignment: AssignId, name: &[u8]) -> Option<bool> {
    search_defined(facts, assignment, name)
}

fn search_defined(facts: &[Defined], assignment: AssignId, name: &[u8]) -> Option<bool> {
    facts
        .binary_search_by(|fact| {
            fact.kind
                .cmp(&FactKind::Defined)
                .then_with(|| fact.assignment.cmp(&Some(assignment)))
                .then_with(|| fact.name.as_slice().cmp(name))
        })
        .ok()
        .map(|index| facts[index].value)
}
/// Preserve ordered CLI definitions (including same-position defsym ties).
/// Only DEFINED operands are probed; ordinary symbol tables are never scanned
/// for scripts without such a query.
#[cold]
#[inline(never)]
pub fn observe_definitions(
    sections: &bald_script_sections::Sections,
    definitions: &[(Vec<u8>, usize, bool)],
    input: &dyn Fn(&[u8], usize) -> bool,
) -> SortedFacts {
    if !needs_definitions(sections) {
        return SortedFacts(Vec::new());
    }
    // Flat successor links avoid a per-name allocation or a quadratic scan
    // when an explicit script contains many assignments.
    let mut positions = std::collections::HashMap::new();
    let mut next = vec![usize::MAX; definitions.len()];
    for (index, (name, _, provide)) in definitions.iter().enumerate().rev() {
        let entry = positions.entry(name.as_slice()).or_insert((usize::MAX, usize::MAX));
        next[index] = entry.0;
        entry.0 = index;
        if !provide {
            entry.1 = index;
        }
    }
    let mut facts = Vec::new();
    for assignment in sections.effective_assignments() {
        let Some(entry) = positions.get_mut(assignment.name.as_bytes()) else {
            continue;
        };
        let at = entry.0;
        if at == usize::MAX {
            continue;
        }
        entry.0 = next[at];
        let boundary = definitions[at].1;
        let names = RefCell::new(Vec::new());
        assignment.expr.any(&|expr| {
            if let Expr::Defined(name) = expr {
                names.borrow_mut().push(name.as_bytes().to_vec());
            }
            false
        });
        let mut names = names.into_inner();
        names.sort_unstable();
        names.dedup();
        for name in names {
            let value = positions
                .get(name.as_slice())
                .is_some_and(|&(_, first)| first != usize::MAX && (definitions[first].1, first) < (boundary, at))
                || input(&name, boundary);
            facts.push(Defined { kind: FactKind::Defined, boundary, assignment: Some(assignment.id), name, value });
        }
    }
    facts.sort_unstable_by(|a, b| a.assignment.cmp(&b.assignment).then_with(|| a.name.cmp(&b.name)));
    SortedFacts(facts)
}

pub fn needs_definitions(sections: &bald_script_sections::Sections) -> bool {
    sections.effective_assignments().any(|assignment| assignment.expr.any(&|expr| matches!(expr, Expr::Defined(_))))
}

/// Retained DSO definitions are visible to DEFINED regardless of input order.
/// Clone only when a retained provider makes a previously false fact true.
#[cold]
pub fn with_dso_definitions(facts: Option<&SortedFacts>, definitions: &[(Vec<u8>, usize)]) -> Option<SortedFacts> {
    if definitions.is_empty() {
        return None;
    }
    let facts = facts?;
    let mut completed: Option<SortedFacts> = None;
    for (index, fact) in facts.iter().enumerate().filter(|(_, fact)| fact.kind == FactKind::Defined && !fact.value) {
        // A self-default observes its pre-assignment value even when opening
        // demand was inactive and only final DSO demand selects the PROVIDE.
        if fact.assignment.is_some_and(|id| {
            let first = facts.partition_point(|f| (f.kind, f.assignment) < (FactKind::Provide, Some(id)));
            facts[first..]
                .iter()
                .take_while(|f| f.kind == FactKind::Provide && f.assignment == Some(id))
                .any(|f| f.name == fact.name)
        }) {
            continue;
        }
        if definitions.binary_search_by(|(name, _)| name.cmp(&fact.name)).is_ok() {
            completed.get_or_insert_with(|| facts.clone()).0[index].value = true;
        }
    }
    completed
}

/// A preceding undefined input has already activated this user PROVIDE.
pub fn input_provided(facts: Option<&SortedFacts>, assignment: bald_script_expr::AssignId) -> bool {
    facts.is_some_and(|facts| provided_at(facts, assignment))
}
/// Activation for a known set of published observations.
pub fn provided_at(facts: &SortedFacts, assignment: bald_script_expr::AssignId) -> bool {
    let first = facts.partition_point(|fact| (fact.kind, fact.assignment) < (FactKind::Provide, Some(assignment)));
    facts[first..]
        .iter()
        .take_while(|fact| fact.kind == FactKind::Provide && fact.assignment == Some(assignment))
        .any(|fact| fact.value)
}
/// Whether an activated user PROVIDE supplies the final conditional name.
pub fn name_provided(facts: Option<&SortedFacts>, name: &[u8]) -> bool {
    facts.is_some_and(|facts| {
        let first = facts.partition_point(|fact| fact.kind < FactKind::Provide);
        facts[first..]
            .iter()
            .take_while(|fact| fact.kind == FactKind::Provide)
            .any(|fact| fact.name == name && fact.value)
    })
}

/// A deferred script observes a default definition that has already run.
pub fn default_provided(facts: Option<&SortedFacts>, assignment: bald_script_expr::AssignId) -> bool {
    facts.is_some_and(|facts| {
        let first = facts.partition_point(|fact| !matches!(fact.kind, FactKind::Default { .. }));
        facts[first..].iter().any(|fact| {
            matches!(fact.kind, FactKind::Default { phase: DefaultPhase::After, .. })
                && fact.assignment == Some(assignment)
                && fact.value
        })
    })
}

/// Final default nodes suppress a PROVIDE; an earlier input can activate a
/// before-default node independently of the merged declaration summary.
pub fn provide_used(facts: Option<&SortedFacts>, assignment: bald_script_expr::AssignId, selected: bool) -> bool {
    !default_provided(facts, assignment) && (selected || input_provided(facts, assignment))
}

/// Accumulate unsorted events while queries see only the initial sorted facts.
/// Retain the driver's existing allocation and absence representation.
pub struct Observations {
    // Reuse the box without ever storing pending rows in a SortedFacts.
    storage: Option<Box<SortedFacts>>,
    facts: Vec<Defined>,
    prefix: usize,
}
impl Observations {
    pub fn new(mut storage: Option<Box<SortedFacts>>) -> Self {
        let facts = storage.as_mut().map_or_else(Vec::new, |sorted| std::mem::take(&mut sorted.0));
        let prefix = facts.len();
        Self { storage, facts, prefix }
    }
    pub fn recorded(&self, assignment: AssignId, name: &[u8]) -> Option<bool> {
        search_defined(&self.facts[..self.prefix], assignment, name)
    }
    pub fn append(&mut self, events: impl IntoIterator<Item = Defined>) {
        self.facts.extend(events);
    }
    pub fn push(&mut self, event: Defined) {
        self.facts.push(event);
    }
    pub fn finish(self) -> Option<Box<SortedFacts>> {
        match self.storage {
            Some(mut storage) => {
                *storage = SortedFacts::new(self.facts);
                Some(storage)
            }
            None if self.facts.is_empty() => None,
            None => Some(Box::new(SortedFacts::new(self.facts))),
        }
    }
}
