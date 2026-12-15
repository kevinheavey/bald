/// A staged patch still belongs to this attempt until the image and any
/// required archive ledger are both published. A declined attempt gives
/// the transaction's output path back to the full linker.
#[must_use]
pub struct ProvisionalImage<'a> {
    output: &'a std::path::Path,
    transaction: &'a bald_output_io::OutputTransaction,
    pending: bool,
}

impl Drop for ProvisionalImage<'_> {
    fn drop(&mut self) {
        if self.pending {
            let _ = self.transaction.discard(self.output);
        }
    }
}

impl<'a> ProvisionalImage<'a> {
    pub fn stage(
        output: &'a std::path::Path,
        file: &std::fs::File,
        transaction: &'a bald_output_io::OutputTransaction,
    ) -> Result<Self, String> {
        bald_output_io::stage_for_patch(output, file, transaction, bald_output_io::OutputMode::Executable)
            .map_err(|error| error.to_string())?;
        Ok(Self { output, transaction, pending: true })
    }

    /// Only a completed publication may be certified by the input cache.
    pub fn write_and_publish(
        mut self,
        par: &bald_par::Par,
        state: &State,
        cache_path: &std::path::Path,
        parallel: bool,
        write: impl FnOnce() -> std::io::Result<()>,
    ) -> Result<Option<bald_elf_replace_state::Saved>, String> {
        let (written, staged) = if parallel {
            std::thread::scope(|scope| {
                let staging = scope.spawn(|| state.stage_image(cache_path));
                (write(), staging.join().unwrap_or(None))
            })
        } else {
            (write(), state.stage_image(cache_path))
        };
        let required = state.selected_members.is_some();
        if written.is_err() || (required && staged.is_none()) || self.transaction.publish(par).is_err() {
            state.publish_stage(cache_path, false);
            return Err("the patched output or its state could not be written".into());
        }
        let saved = state.publish_stage(cache_path, staged.is_some());
        if required && !saved {
            return Err("cannot publish the selected archive members".into());
        }
        self.pending = false;
        // The image is published either way: without its state, the cache
        // records an identity no state has.
        Ok(Some(staged.filter(|_| saved).unwrap_or(bald_elf_replace_state::UNPUBLISHED)))
    }
}
