//! The values of the symbols that a PE linker script assigns.
use bald_pe_write_types::OutputSectionId;
use bald_script_env::{BaseEnv, SectionRef};
use bald_script_expr::Assign;
use bald_script_expr::eval::{SymbolSection, eval_in_section};
use environment::{Environment, Value};
use rustc_hash::FxHashSet;
pub mod environment;
pub mod settle;

/// An assignment to a symbol, and where a pass over the script evaluated it.
pub struct Evaluated<'a> {
    pub assign: &'a Assign,
    pub dot: u64,
    pub current: Option<OutputSectionId>,
    pub section: Option<SectionRef>,
    pub succeeded: bool,
}

/// The value that an assignment gives its symbol, or none if it is a
/// `PROVIDE` of a name that is defined or that nothing refers to.
pub fn evaluate<'w>(
    a: &Assign,
    env: &Environment<'_, '_>,
    section: Option<&SectionRef>,
    wanted: &dyn Fn() -> &'w FxHashSet<&'w [u8]>,
    references: &FxHashSet<&[u8]>,
) -> bald_error_core::Result<Option<Value>> {
    if a.provide
        && (env.symbol(a.name.as_bytes()).is_some() && !env.values.contains_key(a.name.as_bytes())
            || !(references.contains(a.name.as_bytes()) || wanted().contains(a.name.as_bytes())))
    {
        return Ok(None);
    }
    let (value, kind) = eval_in_section(&a.expr, env, section)?;
    let out = match kind {
        SymbolSection::Absolute => None,
        SymbolSection::Dot => env.current.or_else(|| {
            // A top-level dot assignment can precede the first output or
            // move into the gap before another. Retain its section provenance
            // so PE address fields receive base relocations.
            env.prepared
                .order
                .iter()
                .copied()
                .find(|id| {
                    let section = &env.prepared.outsecs[id.index()];
                    let start = env.base + section.rva;
                    value >= start && value < start + section.size
                })
                .or_else(|| {
                    env.prepared
                        .order
                        .iter()
                        .copied()
                        .find(|id| env.base + env.prepared.outsecs[id.index()].rva >= value)
                })
        }),
        SymbolSection::DotIn(SectionRef::Output(id))
        | SymbolSection::BodyDot(SectionRef::Output(id))
        | SymbolSection::Section(SectionRef::Output(id))
        | SymbolSection::Input(SectionRef::Output(id)) => Some(OutputSectionId::from_usize_unchecked(id as usize)),
        SymbolSection::DotIn(SectionRef::Name(name))
        | SymbolSection::BodyDot(SectionRef::Name(name))
        | SymbolSection::Section(SectionRef::Name(name))
        | SymbolSection::Input(SectionRef::Name(name)) => env.prepared.out_index.get(name.as_bytes()).copied(),
        SymbolSection::DotIn(_) | SymbolSection::Section(_) | SymbolSection::BodyDot(_) | SymbolSection::Input(_) => {
            None
        }
    };
    Ok(Some(Value { value, out }))
}
