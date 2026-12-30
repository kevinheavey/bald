//! What a name in a guard table, such as that of an i386 image's exception
//! handlers, stands for. The proof that it finds what a relocation to the
//! name finds is in `verification/aeneas/GuardSearch.lean`.
use crate::RelocTargetContext;
use bald_pe_write_plan::Def;

/// What `search` finds.
#[derive(Clone, Copy)]
pub enum Listed {
    /// A definition, by an input or by the linker.
    Definition(Def),
    /// The slot or the thunk of an import.
    Import(u64),
}

/// Follows `original` as `resolve_name` does, but before the names of weak
/// fallbacks have definitions of their own: `local` has those of local
/// symbols. Tables list no numbers, no image base, and the slot of an import
/// only if they are for `slots`, which list no thunks in turn.
pub fn search<'a>(
    original: &'a [u8],
    context: &RelocTargetContext<'_, 'a>,
    slots: bool,
    local: impl Fn(&[u8]) -> Option<Def>,
) -> Option<Listed> {
    let mut name = original;
    for _ in 0..=context.alternate_names.len() + context.coff_weak.len() {
        if let Some(&definition) = context.definitions.get(name) {
            return Some(Listed::Definition(definition));
        }
        let number = context.absolutes.get(name);
        if number.is_some() {
            return None;
        }
        if let Some(definition) = local(name) {
            return Some(Listed::Definition(definition));
        }
        if name == b"__ImageBase" {
            return None;
        }
        // The slot defines the name even if an object has a weak default for it.
        if let Some(import) = name.strip_prefix(b"__imp_")
            && let Some(&slot) = context.import_slot_rvas.get(import)
        {
            return if slots { Some(Listed::Import(slot)) } else { None };
        }
        if let Some(&fallback) = context.coff_weak.get(name) {
            name = fallback;
            continue;
        }
        if !slots && let Some(&thunk) = context.thunk_rvas.get(name) {
            return Some(Listed::Import(thunk));
        }
        name = context.alternate_names.get(name)?;
    }
    None
}
