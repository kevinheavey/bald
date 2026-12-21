use super::{MapOptions, OutputTransaction};
use anyhow::Context;

impl MapOptions<'_> {
    /// Both final and relocatable links fail if the requested map cannot
    /// be written. This follows GNU ld 2.44 as well as ld.lld.
    #[inline(always)]
    pub fn write(
        self,
        par: &bald_par::Par,
        transaction: &OutputTransaction,
        cross_reference: &[u8],
        render: impl FnOnce(bool, &[u8]) -> Vec<u8>,
    ) -> anyhow::Result<()> {
        self.write_parts(par, transaction, cross_reference, |lld, prefix| vec![render(lld, prefix)])
    }

    /// Keep the map and its cross reference separate until both sinks
    /// have received the same ordered list of pieces.
    #[inline(always)]
    pub fn write_parts(
        self,
        par: &bald_par::Par,
        transaction: &OutputTransaction,
        cross_reference: &[u8],
        render: impl FnOnce(bool, &[u8]) -> Vec<Vec<u8>>,
    ) -> anyhow::Result<()> {
        use std::borrow::Cow;
        use std::io::Write;
        let refs = (!cross_reference.is_empty()).then_some(Cow::Borrowed(cross_reference));
        bald_elf_map::output::dispatch_parts(
            (self.path, self.print),
            self.lld,
            refs.as_slice(),
            |lld| {
                render(lld, self.archive_members)
                    .into_iter()
                    .map(Cow::Owned)
                    .chain(refs.iter().cloned())
                    .collect::<Vec<_>>()
            },
            |path, data| {
                let parts: Vec<_> = data.iter().map(AsRef::as_ref).collect();
                bald_output_prepopulate::artifact::write(par, path, &parts, transaction)
                    .with_context(|| format!("cannot write map file {}", path.display()))
            },
            |data| {
                let mut stdout = std::io::stdout().lock();
                for part in data {
                    stdout.write_all(part)?;
                }
                Ok(())
            },
        )
    }
}
