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
        use std::io::Write;
        bald_elf_map::output::dispatch(
            (self.path, self.print),
            self.lld,
            cross_reference,
            |lld| render(lld, self.archive_members),
            |path, bytes| {
                bald_output_prepopulate::artifact::write(par, path, &[bytes, cross_reference], transaction)
                    .with_context(|| format!("cannot write map file {}", path.display()))
            },
            |bytes| {
                let mut stdout = std::io::stdout().lock();
                stdout.write_all(bytes)?;
                // Without a map, dispatch already sent the cross reference.
                if self.print {
                    stdout.write_all(cross_reference)?;
                }
                Ok(())
            },
        )
    }
}
