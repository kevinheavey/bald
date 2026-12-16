//! Bind basename selectors to captured input occurrences and keep retained
//! roots in the same input index space as the runtime relocation checks.
use bald_validate_bindings::{Bindings, gc::Discarded};
use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported};
use bald_validate_invocation::{Driver, Invocation};
use bald_validate_placement::Locations;

fn files(cmd: &Invocation, count: usize) -> Result<Vec<&[u8]>, ReadError> {
    if !cmd.placement.layout.named_files() {
        return Ok(vec![b""; count]);
    }
    if cmd.inputs.len() != count || cmd.inputs.iter().any(|i| !i.bytes.starts_with(b"\x7fELF")) {
        return Err(Unsupported("file selector requires direct objects".into()));
    }
    cmd.inputs
        .iter()
        .map(|file| {
            file.path
                .file_name()
                .map(|n| n.as_encoded_bytes())
                .ok_or_else(|| Unsupported("input has no basename".into()))
        })
        .collect()
}

pub fn roots(cmd: &Invocation, objects: &[Elf<'_>], bindings: &Bindings<'_>) -> Result<Vec<(usize, usize)>, ReadError> {
    let mut roots = cmd.symbols.live_roots(objects, bindings.winners())?;
    if cmd.placement.scripted() {
        roots.extend(cmd.placement.layout.roots(objects, &files(cmd, objects.len())?));
    }
    Ok(roots)
}

impl crate::Options<'_> {
    pub fn text_entry(&self) -> bool {
        self.invocation.is_some_and(|c| {
            c.driver == Driver::Gnu && c.placement.scripted() && c.entry.is_none() && !c.placement.layout.has_entry()
        })
    }

    pub fn scripted(
        &self,
        objects: &[Elf<'_>],
        out: &Elf<'_>,
        dead: &Discarded,
    ) -> Result<Option<Locations>, ReadError> {
        let Some(cmd) = self.invocation.filter(|c| c.placement.scripted()) else { return Ok(None) };
        if self.icf.is_some() {
            return Err(Unsupported("scripted folding".into()));
        }
        if self.text_entry() {
            let text = out.sections.iter().find(|s| s.name == b".text" && s.flags & 2 != 0);
            if out.entry != text.map_or(0, |s| s.addr) {
                return Err("wrong implicit GNU script entry address".into());
            }
        }
        let names = files(cmd, objects.len())?;
        cmd.placement.layout.locate(objects, &names, dead, out, cmd.driver == Driver::Lld).map(Some)
    }
}
