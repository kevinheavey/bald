//! Retain successful script expression results with the environment reads
//! they actually consumed. Untaken branches introduce no dependencies.
use bald_relink_reuse::{Key, Session};
use bald_script_env::{Env, SectionRef};
use bald_script_env_methods::{Query, observe};
use bald_script_expr::Expr;
use bald_script_expr::eval::SymbolSection;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::cell::{Cell, RefCell};
#[derive(Serialize, Deserialize)]
struct Read {
    effects: usize,
    method: u8,
    name: Option<bald_script_name::Name>,
    section: Option<SectionRef>,
    value: Value,
}
#[derive(Serialize, Deserialize)]
enum Effect {
    Headers,
    Relro(u64, u64, u64),
    Data(u64, u64),
}
#[derive(Serialize, Deserialize)]
struct Record {
    reads: Vec<Read>,
    effects: Vec<Effect>,
    result: (u64, SymbolSection),
}
// Keep the cache wire fields stable. The traced and replayed operations have
// the arguments required by their environment method.
macro_rules! calls {
    (plain: $($plain:ident),*; named: $($named:ident),*; section: $($section:ident),*) => {
        enum Call<'a> {
            $($plain,)*
            $($named(&'a [u8]),)*
            $($section(&'a SectionRef),)*
            SectionLma(&'a [u8], Option<&'a SectionRef>),
        }

        impl<'a> Call<'a> {
            fn parts(self) -> (Query, Option<&'a [u8]>, Option<&'a SectionRef>) {
                match self {
                    $(Self::$plain => (Query::$plain, None, None),)*
                    $(Self::$named(n) => (Query::$named, Some(n), None),)*
                    $(Self::$section(s) => (Query::$section, None, Some(s)),)*
                    Self::SectionLma(n, s) => (Query::SectionLma, Some(n), s),
                }
            }

            fn decode(read: &'a Read) -> Option<Self> {
                let name = read.name.as_deref();
                let section = read.section.as_ref();
                Some(match Query::from_id(read.method)? {
                    $(Query::$plain => {
                        if name.is_some() || section.is_some() { return None; }
                        Self::$plain
                    },)*
                    $(Query::$named => {
                        if section.is_some() { return None; }
                        Self::$named(name?)
                    },)*
                    $(Query::$section => {
                        if name.is_some() { return None; }
                        Self::$section(section?)
                    },)*
                    Query::SectionLma => Self::SectionLma(name?, section),
                })
            }
        }
    };
}
calls! {
    plain: AssignmentName, Lld, Dot, AlignDot, DotSection, DotProvenance, SaneExpr, DataSegmentPageSize,
        RelroAdjustment, HeadersSize, MaxPageSize, CommonPageSize, RelroEnabled;
    named: SectionLmaEffectful, Symbol, SymbolProvenance, SymbolFromDot, SymbolSection, Defined, Section,
        SectionIdentity, SectionExists, SectionHasAt, SectionVmaProcessed, Region, RegionOrigin, RegionLength,
        Defers, SegmentStart, SectionAlign;
    section: SectionRefProcessed, SectionRef
}

#[test]
fn invalid_query_arguments_cannot_be_replayed() {
    let mut read = Read { effects: 0, method: Query::Symbol.id(), name: None, section: None, value: Value::Null };
    assert!(Call::decode(&read).is_none());
    read.name = Some(b"x".as_slice().into());
    assert!(matches!(Call::decode(&read), Some(Call::Symbol(b"x"))));
    read.method = Query::Dot.id();
    assert!(Call::decode(&read).is_none());
}

struct Trace<'a> {
    env: &'a dyn Env,
    reads: RefCell<Vec<Read>>,
    effects: RefCell<Vec<Effect>>,
    reusable: Cell<bool>,
}
impl Trace<'_> {
    fn read<T: Serialize>(&self, call: Call<'_>, value: T) -> T {
        let (query, name, section) = call.parts();
        match serde_json::to_value(&value) {
            Ok(encoded) => self.reads.borrow_mut().push(Read {
                effects: self.effects.borrow().len(),
                method: query.id(),
                name: name.map(Into::into),
                section: section.cloned(),
                value: encoded,
            }),
            Err(_) => self.reusable.set(false),
        }
        value
    }
}
impl Env for Trace<'_> {
    fn section_ref_processed(&self, section: &SectionRef) -> bool {
        self.read(Call::SectionRefProcessed(section), self.env.section_ref_processed(section))
    }
    fn section_lma_effectful(&self, name: &[u8]) -> bool {
        self.read(Call::SectionLmaEffectful(name), self.env.section_lma_effectful(name))
    }
    fn assignment_name(&self) -> Option<&[u8]> {
        self.read(Call::AssignmentName, self.env.assignment_name())
    }
    fn lld(&self) -> bool {
        self.read(Call::Lld, self.env.lld())
    }
    fn dot(&self) -> u64 {
        self.read(Call::Dot, self.env.dot())
    }
    fn align_dot(&self) -> u64 {
        self.read(Call::AlignDot, self.env.align_dot())
    }
    fn dot_section(&self) -> Option<SectionRef> {
        self.read(Call::DotSection, self.env.dot_section())
    }
    fn dot_provenance(&self) -> (Option<SectionRef>, bool) {
        self.read(Call::DotProvenance, self.env.dot_provenance())
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        self.read(Call::Symbol(name), self.env.symbol(name))
    }
    fn symbol_provenance(&self, name: &[u8]) -> (Option<SectionRef>, bald_script_env::SymbolOrigin) {
        self.read(Call::SymbolProvenance(name), self.env.symbol_provenance(name))
    }
    fn symbol_from_dot(&self, name: &[u8]) -> bool {
        self.read(Call::SymbolFromDot(name), self.env.symbol_from_dot(name))
    }
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        self.read(Call::SymbolSection(name), self.env.symbol_section(name))
    }
    fn sane_expr(&self) -> bool {
        self.read(Call::SaneExpr, self.env.sane_expr())
    }
    fn defined(&self, name: &[u8]) -> bool {
        self.read(Call::Defined(name), self.env.defined(name))
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        self.read(Call::Section(name), self.env.section(name))
    }
    fn section_identity(&self, name: &[u8]) -> SectionRef {
        self.read(Call::SectionIdentity(name), self.env.section_identity(name))
    }
    fn section_ref(&self, section: &SectionRef) -> Option<(u64, u64)> {
        self.read(Call::SectionRef(section), self.env.section_ref(section))
    }
    fn section_exists(&self, name: &[u8]) -> bool {
        self.read(Call::SectionExists(name), self.env.section_exists(name))
    }
    fn section_has_at(&self, name: &[u8]) -> bool {
        self.read(Call::SectionHasAt(name), self.env.section_has_at(name))
    }
    fn section_vma_processed(&self, name: &[u8]) -> bool {
        self.read(Call::SectionVmaProcessed(name), self.env.section_vma_processed(name))
    }
    fn section_lma(&self, name: &[u8], scope: Option<&SectionRef>) -> Option<u64> {
        if !self.env.lld() && self.section_lma_effectful(name) {
            self.reusable.set(false);
        }
        self.read(Call::SectionLma(name, scope), self.env.section_lma(name, scope))
    }
    fn region(&self, name: &[u8]) -> Option<(u64, u64)> {
        self.read(Call::Region(name), self.env.region(name))
    }
    fn region_origin(&self, name: &[u8]) -> Option<u64> {
        self.read(Call::RegionOrigin(name), self.env.region_origin(name))
    }
    fn region_length(&self, name: &[u8]) -> Option<u64> {
        self.read(Call::RegionLength(name), self.env.region_length(name))
    }
    fn data_segment_page_size(&self) -> u64 {
        self.read(Call::DataSegmentPageSize, self.env.data_segment_page_size())
    }
    fn relro_adjustment(&self) -> Option<bald_script_relro_types::RelroAdjustment> {
        self.read(Call::RelroAdjustment, self.env.relro_adjustment())
    }
    fn defers(&self, name: &[u8]) -> bool {
        self.read(Call::Defers(name), self.env.defers(name))
    }
    fn headers_size(&self) -> u64 {
        self.read(Call::HeadersSize, self.env.headers_size())
    }
    fn max_page_size(&self) -> u64 {
        self.read(Call::MaxPageSize, self.env.max_page_size())
    }
    fn common_page_size(&self) -> u64 {
        self.read(Call::CommonPageSize, self.env.common_page_size())
    }
    fn segment_start(&self, name: &str) -> Option<u64> {
        self.read(Call::SegmentStart(name.as_bytes()), self.env.segment_start(name))
    }
    fn section_align(&self, name: &[u8]) -> Option<u64> {
        self.read(Call::SectionAlign(name), self.env.section_align(name))
    }
    fn relro_enabled(&self) -> bool {
        self.read(Call::RelroEnabled, self.env.relro_enabled())
    }
    fn note_relro_end(&self, raw: u64, rounded: u64, prefix_end: u64) {
        self.env.note_relro_end(raw, rounded, prefix_end);
        self.effects.borrow_mut().push(Effect::Relro(raw, rounded, prefix_end));
    }
    fn note_headers_read(&self) {
        self.env.note_headers_read();
        self.effects.borrow_mut().push(Effect::Headers);
    }
    fn note_data_segment(&self, address: u64, page: u64) {
        self.env.note_data_segment(address, page);
        self.effects.borrow_mut().push(Effect::Data(address, page));
    }
    fn note_assert(&self, message: &[u8]) -> bool {
        // Assertions belong to the current pass and its diagnostics.
        self.reusable.set(false);
        self.env.note_assert(message)
    }
    fn effect_checkpoint(&self) -> Option<Box<dyn FnOnce() + '_>> {
        // Restoring the inner environment would not rewind `effects`; the
        // caller of the trace owns the only transaction.
        None
    }
}
/// Replay a recorded read through the reader shared with the conformance test.
fn matches(read: &Read, env: &dyn Env) -> Option<bool> {
    let (query, name, section) = Call::decode(read)?.parts();
    let value = observe(env, query, name, section)?;
    Some(value == read.value)
}
fn eval_in_section(
    expression: &Expr,
    env: &dyn Env,
    section: Option<&SectionRef>,
    session: Option<&Session>,
) -> bald_error_core::Result<(u64, SymbolSection)> {
    let Some(session) = session else {
        return bald_script_expr::eval::eval_in_section(expression, env, section);
    };
    let mut key = Key::default();
    key.bytes(b"script-expression");
    key.bytes(format!("{expression:?}").as_bytes());
    key.bytes(format!("{section:?}").as_bytes());
    key.word(env.dot());
    key.word(env.headers_size());
    key.word(env.max_page_size());
    key.word(env.common_page_size());
    let key = key.finish();
    if let Some(bytes) = session.probe_plan(bald_relink_reuse::PlanPhase::ScriptExpressions, key)
        && let Ok(record) = serde_json::from_slice::<Record>(&bytes)
        && validate(&record, env)
    {
        for effect in &record.effects {
            apply(effect, env);
        }
        session.accept_plan(bald_relink_reuse::PlanPhase::ScriptExpressions, key, bytes);
        return Ok(record.result);
    }
    let trace = Trace { env, reads: RefCell::default(), effects: RefCell::default(), reusable: Cell::new(true) };
    let result = bald_script_expr::eval::eval_in_section(expression, &trace, section)?;
    if trace.reusable.get()
        && (trace.reads.borrow().iter().all(|r| r.effects == 0) || env.effect_checkpoint().is_some())
    {
        let record =
            Record { reads: trace.reads.into_inner(), effects: trace.effects.into_inner(), result: result.clone() };
        if let Ok(bytes) = serde_json::to_vec(&record) {
            session.record(key, &bytes);
        }
    }
    Ok(result)
}

fn apply(effect: &Effect, env: &dyn Env) {
    match *effect {
        Effect::Headers => env.note_headers_read(),
        Effect::Relro(raw, rounded, prefix_end) => env.note_relro_end(raw, rounded, prefix_end),
        Effect::Data(address, page) => env.note_data_segment(address, page),
    }
}
fn validate(record: &Record, env: &dyn Env) -> bool {
    let stateful = record.reads.iter().any(|r| r.effects != 0);
    let restore = if stateful {
        let Some(restore) = env.effect_checkpoint() else {
            return false;
        };
        Some(restore)
    } else {
        None
    };
    let mut at = 0;
    let valid = record.reads.iter().all(|read| {
        if read.effects < at || read.effects > record.effects.len() {
            return false;
        }
        for effect in &record.effects[at..read.effects] {
            apply(effect, env);
        }
        at = read.effects;
        matches(read, env) == Some(true)
    });
    if let Some(restore) = restore {
        restore();
    }
    valid
}
#[cfg(test)]
mod tests;

/// GNU dot assignments have a distinct VMA-processing phase. Other values
/// retain the ordinary dependency-traced expression reuse path.
#[inline]
pub fn eval_assignment(
    e: &Expr,
    env: &dyn Env,
    section: Option<&SectionRef>,
    reuse: Option<&bald_relink_reuse::Session>,
    dot: bool,
    script: &bald_script_sections::Sections,
) -> bald_error_core::Result<(u64, SymbolSection)> {
    if dot && !env.lld() {
        return bald_script_expr::eval::eval_dot(e, env, section);
    }
    let result = eval_in_section(e, env, section, reuse)?;
    // GNU ld: a number assigned to `.` inside an output section is an offset
    // from the section's start (`.foo 0x10000 : { . = 4; }`), in every
    // personality (gold PRs 13023, 13163).
    if dot
        && let Some(section @ (SectionRef::Output(_) | SectionRef::Name(_))) = section
        && bald_script_dot_offset::is_offset(e, env, script, section)
    {
        return Ok((result.0.wrapping_add(bald_script_env::values::vma(env, section)), result.1));
    }
    Ok(result)
}
