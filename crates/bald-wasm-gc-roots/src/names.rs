//! The names that options ask to export.
use anyhow::Result;
use bald_wasm_binary::Ref;

/// What decides how a name is exported.
pub(crate) trait Naming {
    /// Whether nothing needs to be looked up for `name`, as when the linker makes what it stands for.
    fn settled(&mut self, name: &str) -> bool;
    /// The definition that an export of `name` finds, and what the export is called.
    fn definition(&self, name: &str) -> Option<(Ref, String)>;
    fn export(&mut self, r: Ref, export: String) -> Result<()>;
    fn missing(&mut self, name: &str) -> Result<()>;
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
            None => naming.missing(name)?,
        }
    }
    Ok(())
}
