//! A pending RELR encoding exclusively borrows the placement that produced
//! it. During the remaining size checks the caller can only read the layout.
//! Finishing consumes the borrow, with no table returned to carry to a retry.
use super::{EntrySize, FileRef, Layout, RelrPass, ReservedTable, Resolution, Result, settle_relr};

pub(super) struct Generation<'pass, 'link> {
    layout: &'pass mut Layout<'link>,
    table: Option<ReservedTable<Vec<u64>>>,
    size: EntrySize,
}

impl<'pass, 'link> Generation<'pass, 'link> {
    #[inline(always)]
    pub(super) fn encode(
        layout: &'pass mut Layout<'link>,
        par: &bald_par::Par,
        files: &[FileRef<'link>],
        resolution: &Resolution<'link>,
        size: EntrySize,
    ) -> Result<Self> {
        let relr = layout.dynamic.info.as_ref().and_then(|info| info.layout.relr_dyn_sec);
        let table = match relr {
            Some(id) => {
                let words = bald_reloc::relr_words(par, files, resolution, layout, size.bytes())?;
                Some(ReservedTable { bytes: layout.sections.outsecs[id].size, words })
            }
            None => None,
        };
        Ok(Self { layout, table, size })
    }

    #[inline(always)]
    pub(super) fn layout(&self) -> &Layout<'link> {
        self.layout
    }

    #[inline(always)]
    pub(super) fn finish(self, hint: &mut u64, other_sizes_fit: bool) -> Result<bool> {
        let RelrPass::Ready(words) = settle_relr(hint, self.table, self.size, other_sizes_fit) else {
            return Ok(false);
        };
        // Only the settled image's ASSERTs count.
        if let Some(message) = &self.layout.script.assertion_failure {
            return Err(bald_error::message_bytes(
                bald_error_core::ErrorKind::InvalidInvocation,
                "linker script assertion failed: ",
                message,
            )
            .into_anyhow());
        }
        self.layout.relocations.relr = words;
        Ok(true)
    }
}
