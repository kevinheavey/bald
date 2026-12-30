//! The names that options ask to export.
use anyhow::{Error, Result};
use bald_wasm_binary::Ref;

/// What asks for a name.
pub(crate) enum Asker {
    Entry,
    Export,
    /// A stub library, whose symbol depends on the name.
    Library,
}

/// What decides how a name is exported.
pub(crate) trait Naming {
    /// Whether nothing needs to be looked up for `name`, as when the linker makes what it stands for.
    fn settled(&mut self, name: &str) -> bool;
    /// The definition that an export of `name` finds, and what the export is called.
    fn definition(&self, name: &str) -> Option<(Ref, String)>;
    fn export(&mut self, r: Ref, export: String) -> Result<()>;
    /// Whether names may be missing.
    fn optional(&self) -> bool;
    /// Whether a shared library defines `name`. It is not exported then.
    fn shared(&self, name: &str) -> bool;
    fn asker(&mut self, name: &str) -> Asker;
    /// Whether `name` has only weak references, to a function that can be absent.
    fn weak(&mut self, name: &str) -> bool;
    /// Remember that a library lacks `name`.
    fn stub(&mut self, name: &str);
    /// The error of an entry point that nothing defines.
    fn no_entry(&self, name: &str) -> Error;
    /// Record that nothing defines an export, if options make that an error.
    fn no_export(&mut self, name: &str);
}

/// Refuse `name`, which nothing defines, unless it can stay missing.
fn missing(naming: &mut impl Naming, name: &str) -> Result<()> {
    if naming.optional() || naming.shared(name) {
        return Ok(());
    }
    match naming.asker(name) {
        Asker::Entry => return Err(naming.no_entry(name)),
        // wasm-ld requires these whatever the unresolved-symbol policy.
        Asker::Library => naming.stub(name),
        Asker::Export => {
            if !naming.weak(name) {
                naming.no_export(name);
            }
        }
    }
    Ok(())
}

/// Export each name, and queue its definition.
pub(crate) fn export_names(naming: &mut impl Naming, names: &[String], queue: &mut Vec<Ref>) -> Result<()> {
    for name in names {
        if naming.settled(name) {
            continue;
        }
        match naming.definition(name) {
            Some((r, export)) => {
                naming.export(r, export)?;
                queue.push(r);
            }
            None => missing(naming, name)?,
        }
    }
    Ok(())
}
