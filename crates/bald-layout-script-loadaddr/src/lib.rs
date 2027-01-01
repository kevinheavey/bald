//! Demand-driven explicit AT queries, without recursive dependency evaluation.
pub mod effects;
pub mod settled;
use bald_failure::Failure;
use bald_script_env::{DotProvenance, Env, SectionRef, SymbolOrigin};
use bald_script_expr::Expr;
use bald_script_relro_types::RelroAdjustment;
use rustc_hash::{FxHashMap, FxHashSet};
use settled::{Fixed, Read, Settled};
use std::cell::{Cell, RefCell};

enum Effect {
    Headers,
    Data(u64, u64),
    Relro(u64, u64, u64),
    Assert(Vec<u8>),
    Nested(usize),
}
/// The effects of one evaluated expression.
struct Log {
    effects: Vec<Effect>,
    /// Only header reads, if any. These need no second replay.
    headers: bool,
}
fn record(arena: &mut Vec<Log>, effects: Vec<Effect>) -> usize {
    let headers = effects.iter().all(|effect| match effect {
        Effect::Headers => true,
        Effect::Nested(index) => arena[*index].headers,
        Effect::Data(..) | Effect::Relro(..) | Effect::Assert(_) => false,
    });
    arena.push(Log { effects, headers });
    arena.len() - 1
}
fn commit(effects: &[Effect], arena: &[Log], env: &dyn Env) -> Result<(), Failure> {
    let mut stack = vec![effects.iter()];
    let mut replayed = FxHashSet::default();
    while let Some(events) = stack.last_mut() {
        match events.next() {
            Some(Effect::Headers) => env.note_headers_read(),
            Some(Effect::Data(start, page)) => env.note_data_segment(*start, *page),
            Some(Effect::Relro(end, rounded, prefix)) => env.note_relro_end(*end, *rounded, *prefix),
            Some(Effect::Assert(message)) => {
                if env.note_assert(message) {
                    return Err(Failure::Unproven);
                }
            }
            Some(Effect::Nested(index)) => {
                let log = &arena[*index];
                if !log.headers || replayed.insert(*index) {
                    stack.push(log.effects.iter());
                }
            }
            None => {
                stack.pop();
            }
        }
    }
    Ok(())
}
struct Completed {
    value: u64,
    page: u64,
    effects: usize,
    settled: bool,
}
type Bases<'a> = dyn Fn(&[u8]) -> Option<&'a Expr> + 'a;
type Key = (usize, u64);
enum Task<'a> {
    Visit(&'a Expr),
    Choose(&'a Expr, &'a Expr, &'a Expr),
}
struct Frame<'a> {
    expression: &'a Expr,
    key: Key,
    walk: Vec<Task<'a>>,
    /// Its conditions read only what is fixed.
    settled: bool,
}
impl<'a> Frame<'a> {
    fn new(expression: &'a Expr, key: Key, stable: bool) -> Self {
        Self { expression, key, walk: if stable { vec![Task::Visit(expression)] } else { Vec::new() }, settled: true }
    }
}
struct Context<'a, 'b> {
    env: &'b dyn Env,
    bases: &'b Bases<'a>,
    completed: &'b FxHashMap<Key, Completed>,
    missing: Cell<Option<(&'a Expr, Key)>>,
    effects: RefCell<Vec<Effect>>,
    page: Cell<u64>,
    loads: Option<(&'b Settled, &'b Fixed<'b>)>,
    settled: Cell<bool>,
}
fn identity(expression: &Expr) -> usize {
    std::ptr::from_ref(expression) as usize
}
fn key(expression: &Expr, env: &dyn Env) -> Key {
    // This is the only expression-readable cell changed by AT effects.
    (identity(expression), env.data_segment_page_size())
}
/// GNU ld sizes a body before it sets its section's LMA, so the body's own
/// `LOADADDR` reads the previous pass's (before one, the address).
pub fn own_body(lld: bool, scope: Option<&SectionRef>, name: &[u8], output_named: &dyn Fn(usize) -> bool) -> bool {
    match scope.filter(|_| !lld) {
        Some(SectionRef::Name(scope)) => scope.as_bytes() == name,
        Some(SectionRef::Output(index)) => output_named(*index as usize),
        Some(SectionRef::Undefined) | None => false,
    }
}
/// The same caller scope applies along an AT/LOADADDR dependency chain.
/// Discover only dependencies the evaluator demands, so untaken branches
/// neither become errors nor introduce false cycles.
pub fn evaluate<'a>(
    expression: &'a Expr,
    env: &dyn Env,
    scope: Option<&SectionRef>,
    bases: &Bases<'a>,
    stable: &dyn Fn() -> bool,
    loads: Option<(&Settled, &Fixed<'_>)>,
) -> Option<u64> {
    if let Expr::Num(value) = expression {
        return Some(*value);
    }
    if !expression.any(&|node| matches!(node, Expr::LoadAddr(_))) {
        return bald_script_expr::eval::eval_load_query::<false>(expression, env, scope, None).ok();
    }
    // The scope is part of what a value depends on.
    let loads = loads.filter(|_| scope.is_none());
    let kept = |key: Key| loads.and_then(|(loads, _)| loads.get(key));
    if let Some(value) = kept(key(expression, env)) {
        return Some(value);
    }
    let stable = stable() && !env.lld();
    let mut stack = vec![Frame::new(expression, key(expression, env), stable)];
    let mut active = FxHashSet::from_iter([identity(expression)]);
    let mut completed = FxHashMap::default();
    let mut arena = Vec::new();
    let mut truths: FxHashMap<usize, (bool, usize)> = FxHashMap::default();
    'frames: while let Some(frame) = stack.last_mut() {
        let (current, current_key) = (frame.expression, frame.key);
        // Stable AT graphs can prepare all actually selected dependencies in
        // one AST walk. A wide expression then evaluates once, not once per
        // missing operand. Conditional branches remain lazy.
        while let Some(task) = stack.last_mut().unwrap().walk.pop() {
            match task {
                Task::Visit(Expr::LoadAddr(name)) => {
                    if let Some(dependency) = bases(name)
                        && !matches!(dependency, Expr::Num(_))
                        && !completed.contains_key(&key(dependency, env))
                        && kept(key(dependency, env)).is_none()
                    {
                        if !active.insert(identity(dependency)) {
                            break 'frames;
                        }
                        stack.push(Frame::new(dependency, key(dependency, env), stable));
                        continue 'frames;
                    }
                }
                Task::Visit(Expr::Cond(condition, yes, no)) => {
                    let walk = &mut stack.last_mut().unwrap().walk;
                    walk.push(Task::Choose(condition, yes, no));
                    walk.push(Task::Visit(condition));
                }
                Task::Visit(node) => {
                    stack.last_mut().unwrap().walk.extend(node.children().map(Task::Visit));
                }
                Task::Choose(condition, yes, no) => {
                    let context = Context {
                        env,
                        bases,
                        completed: &completed,
                        missing: Cell::new(None),
                        effects: RefCell::default(),
                        page: Cell::new(current_key.1),
                        loads,
                        settled: Cell::new(true),
                    };
                    let Ok(value) = bald_script_expr::eval::eval_load_query::<true>(
                        condition,
                        &context,
                        scope,
                        Some(&|expression| {
                            truths.get(&identity(expression)).map(|&(value, log)| {
                                context.effects.borrow_mut().push(Effect::Nested(log));
                                value
                            })
                        }),
                    ) else {
                        break 'frames;
                    };
                    let yes_taken = value != 0;
                    let settled = context.settled.get();
                    let log = record(&mut arena, context.effects.into_inner());
                    truths.insert(identity(condition), (yes_taken, log));
                    let frame = stack.last_mut().unwrap();
                    frame.settled &= settled;
                    frame.walk.push(Task::Visit(if yes_taken { yes } else { no }));
                }
            }
        }
        let context = Context {
            env,
            bases,
            completed: &completed,
            missing: Cell::new(None),
            effects: RefCell::default(),
            page: Cell::new(current_key.1),
            loads,
            settled: Cell::new(true),
        };
        let known: &dyn Fn(&Expr) -> Option<bool> = &|expression| {
            truths.get(&identity(expression)).map(|&(value, log)| {
                context.effects.borrow_mut().push(Effect::Nested(log));
                value
            })
        };
        let result =
            bald_script_expr::eval::eval_load_query::<false>(current, &context, scope, stable.then_some(known));
        if let Some((dependency, dependency_key)) = context.missing.get() {
            if !active.insert(identity(dependency)) {
                break;
            }
            // Dependencies start with the caller's virtual prefix state.
            stack.push(Frame::new(dependency, dependency_key, stable));
        } else {
            let value = match result {
                Ok(value) => value,
                Err(_) => break,
            };
            let settled = context.settled.get() && stack.last().unwrap().settled;
            if settled && let Some((loads, _)) = loads {
                loads.insert(current_key, value);
            }
            if stack.len() == 1 {
                return commit(&context.effects.into_inner(), &arena, env).map(|()| value).ok();
            }
            let page = context.page.get();
            let effects = record(&mut arena, context.effects.into_inner());
            completed.insert(current_key, Completed { value, page, effects, settled });
            active.remove(&identity(current));
            stack.pop();
        }
    }
    None
}

impl Context<'_, '_> {
    fn reads(&self, read: Read<'_>) {
        if self.settled.get() && !self.loads.is_some_and(|(loads, fixed)| loads.reads(fixed, read)) {
            self.settled.set(false);
        }
    }
}
impl Env for Context<'_, '_> {
    fn section_ref_processed(&self, section: &SectionRef) -> bool {
        self.settled.set(false);
        self.env.section_ref_processed(section)
    }
    fn assignment_name(&self) -> Option<&[u8]> {
        self.settled.set(false);
        self.env.assignment_name()
    }
    fn lld(&self) -> bool {
        self.env.lld()
    }
    fn dot(&self) -> u64 {
        self.settled.set(false);
        self.env.dot()
    }
    fn align_dot(&self) -> u64 {
        self.settled.set(false);
        self.env.align_dot()
    }
    fn dot_section(&self) -> Option<SectionRef> {
        self.settled.set(false);
        self.env.dot_section()
    }
    fn dot_provenance(&self) -> DotProvenance {
        self.settled.set(false);
        self.env.dot_provenance()
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        self.reads(Read::Symbol(name));
        self.env.symbol(name)
    }
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        self.reads(Read::Symbol(name));
        self.env.symbol_section(name)
    }
    fn symbol_provenance(&self, name: &[u8]) -> (Option<SectionRef>, SymbolOrigin) {
        self.reads(Read::Symbol(name));
        self.env.symbol_provenance(name)
    }
    fn symbol_from_dot(&self, name: &[u8]) -> bool {
        self.reads(Read::Symbol(name));
        self.env.symbol_from_dot(name)
    }
    fn sane_expr(&self) -> bool {
        self.env.sane_expr()
    }
    fn defined(&self, name: &[u8]) -> bool {
        self.reads(Read::Symbol(name));
        self.env.defined(name)
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        self.reads(Read::Section(name));
        self.env.section(name)
    }
    fn section_identity(&self, name: &[u8]) -> SectionRef {
        self.env.section_identity(name)
    }
    fn section_ref(&self, section: &SectionRef) -> Option<(u64, u64)> {
        if !self.loads.is_some_and(|(loads, fixed)| loads.reads_section(fixed, section)) {
            self.settled.set(false);
        }
        self.env.section_ref(section)
    }
    fn section_exists(&self, name: &[u8]) -> bool {
        self.env.section_exists(name)
    }
    fn section_has_at(&self, name: &[u8]) -> bool {
        self.env.section_has_at(name)
    }
    fn section_vma_processed(&self, name: &[u8]) -> bool {
        self.settled.set(false);
        self.env.section_vma_processed(name)
    }
    fn section_lma(&self, name: &[u8], scope: Option<&SectionRef>) -> Option<u64> {
        let Some(base) = (self.bases)(name) else {
            self.reads(Read::LoadAddress(name));
            return self.env.section_lma(name, scope);
        };
        if let Expr::Num(value) = base {
            return Some(*value);
        }
        let key = key(base, self);
        if let Some(completed) = self.completed.get(&key) {
            self.effects.borrow_mut().push(Effect::Nested(completed.effects));
            self.page.set(completed.page);
            self.settled.set(self.settled.get() && completed.settled);
            Some(completed.value)
        } else if let Some(value) = self.loads.and_then(|(loads, _)| loads.get(key)) {
            Some(value)
        } else {
            self.missing.set(Some((base, key)));
            None
        }
    }
    fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
        self.env.region(name)
    }
    fn region_origin(&self, name: &[u8]) -> Option<u64> {
        self.env.region_origin(name)
    }
    fn region_length(&self, name: &[u8]) -> Option<u64> {
        self.env.region_length(name)
    }
    fn data_segment_page_size(&self) -> u64 {
        self.page.get()
    }
    fn relro_adjustment(&self) -> Option<RelroAdjustment> {
        self.settled.set(false);
        self.env.relro_adjustment()
    }
    fn relro_enabled(&self) -> bool {
        self.env.relro_enabled()
    }
    fn defers(&self, name: &[u8]) -> bool {
        self.settled.set(false);
        self.env.defers(name)
    }
    fn headers_size(&self) -> u64 {
        self.env.headers_size()
    }
    fn max_page_size(&self) -> u64 {
        self.env.max_page_size()
    }
    fn common_page_size(&self) -> u64 {
        self.env.common_page_size()
    }
    fn segment_start(&self, name: &str) -> Option<u64> {
        self.env.segment_start(name)
    }
    fn section_align(&self, name: &[u8]) -> Option<u64> {
        self.reads(Read::Alignment(name));
        self.env.section_align(name)
    }
    fn note_headers_read(&self) {
        self.settled.set(false);
        self.effects.borrow_mut().push(Effect::Headers);
    }
    fn note_data_segment(&self, start: u64, page: u64) {
        self.settled.set(false);
        self.page.set(page);
        self.effects.borrow_mut().push(Effect::Data(start, page));
    }
    fn note_relro_end(&self, end: u64, rounded: u64, prefix: u64) {
        self.settled.set(false);
        self.effects.borrow_mut().push(Effect::Relro(end, rounded, prefix));
    }
    fn note_assert(&self, message: &[u8]) -> bool {
        self.settled.set(false);
        self.effects.borrow_mut().push(Effect::Assert(message.to_vec()));
        false
    }
    fn effect_checkpoint(&self) -> Option<Box<dyn FnOnce() + '_>> {
        let page = self.page.get();
        let length = self.effects.borrow().len();
        Some(Box::new(move || {
            self.page.set(page);
            self.effects.borrow_mut().truncate(length);
        }))
    }
}

#[cfg(test)]
mod tests;
