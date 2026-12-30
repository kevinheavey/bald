use super::{Disowned, ReadyToSeal, RepairedNotes, Transaction};
use crate::{
    patched_identity, write_cache_rename_fields, write_code_root, write_note_time, write_patch_fields,
    write_repair_fields,
};
use bald_fast_relink_plan::{CacheRenamePlan, CacheUpdatePlan, FastPatchPlan, ForeignChanges, NullUpdatePlan};
use bald_input_cache_format::CacheHeader;
use std::{io, path::Path};

pub(crate) struct PreparedNull<'c>(Transaction<'c>);

impl<'c> Transaction<'c> {
    pub(crate) fn prepare_null(mut self, plan: &NullUpdatePlan) -> Option<PreparedNull<'c>> {
        // Inputs restored with new times or renamed all repair their fields
        // here: 32,000 renamed objects took 2.1 s with a `pwrite` for each.
        self.map_for(field_owners(plan));
        let valid = write_repair_fields(plan, &mut |at, bytes| self.write(at, bytes))
            && plan
                .rename
                .as_ref()
                .is_none_or(|rename| write_cache_rename_fields(&mut |at, bytes| self.write(at, bytes), rename))
            && ((plan.repairs.is_empty() && plan.rename.is_none()) || self.reseal_notes());
        valid.then_some(PreparedNull(self))
    }

    pub(crate) fn prepare_patch(mut self, plan: &FastPatchPlan) -> Option<ReadyToSeal<'c>> {
        // A root is published only while the cache is disowned.
        if plan.cache.code_root.is_some() && !self.withdraw_identity() {
            return None;
        }
        // Keep the established small-batch writes; the paired crossover sweep
        // starts the mapped route at 64 files.
        self.map_for(plan.output.files.len() + field_owners(&plan.cache));
        let fields_valid =
            write_repair_fields(&plan.cache, &mut |offset, bytes| self.write(offset, bytes))
                && write_patch_fields(&plan.output, &mut |offset, bytes| self.write(offset, bytes))
                && plan.cache.rename.as_ref().is_none_or(|rename| {
                    write_cache_rename_fields(&mut |offset, bytes| self.write(offset, bytes), rename)
                })
                && self.reseal_notes()
                && write_code_root(&plan.cache, &mut |offset, bytes| self.write(offset, bytes));
        if !fields_valid {
            return None;
        }
        Some(ReadyToSeal(self))
    }

    pub(crate) fn prepare_foreign(
        mut self,
        plan: &ForeignChanges,
        revision: Option<std::num::NonZeroU128>,
    ) -> Option<ReadyToSeal<'c>> {
        // Even a removal without additions requires rebuilding the manifest.
        if plan.churn.is_some() || (plan.cache.code_root.is_some() || revision.is_some()) && !self.withdraw_identity() {
            return None;
        }
        // Match the established ELF batch policy while retaining the final
        // output-identity commit marker and notes checksum ordering below.
        // A Rust build renames every codegen unit's object, which repairs
        // each one's times and rewrites its path: hundreds of fields, one
        // `pwrite` each, 2.4 ms of a 25 ms ripgrep re-place.
        self.map_for(plan.files.len() + field_owners(&plan.cache));
        let mut write = |offset, bytes: &[u8]| self.write(offset, bytes);
        let mut fields_valid = write_repair_fields(&plan.cache, &mut write);
        for input in &plan.files {
            let fields = input.fields?;
            if let Some(time) = input.verified_time {
                fields_valid &= write_note_time(&mut write, fields.mtime(), time);
            }
            fields_valid &= write(fields.hash(), &input.content_hash.to_le_bytes());
            fields_valid &= write(fields.size(), &(input.data.len() as u64).to_le_bytes());
        }
        fields_valid &= plan.cache.rename.as_ref().is_none_or(|rename| write_cache_rename_fields(&mut write, rename));
        self.unmap();
        if !fields_valid
            || !self.reseal_notes()
            || !write_code_root(&plan.cache, &mut |offset, bytes| self.write(offset, bytes))
        {
            return None;
        }
        ReadyToSeal(self).with_elf_state(revision)
    }
}

/// The inputs whose times or paths the plan rewrites; one with both counts twice.
fn field_owners(plan: &CacheUpdatePlan) -> usize {
    plan.repairs.len() + plan.rename.as_ref().map_or(0, |rename| rename.writes.len())
}

impl PreparedNull<'_> {
    pub(crate) fn publish(mut self, par: &bald_par::Par, out: &Path, restored: bool) {
        if restored {
            // Restoration installs a new inode. Times alone would leave the cache naming the old one.
            if let Some(identity) = patched_identity(par, self.0.cache, out, None) {
                self.0.write_header(&CacheHeader::output_identity_patch(identity));
            }
        } else if let Some(stat) = bald_output_stat::stat_output(out) {
            self.0.write_header(&CacheHeader::output_times_patch(stat.identity.mtime_ns, stat.change_ns));
        }
    }
}

impl<'c> Disowned<'c> {
    pub fn prepare_churn_with_state(
        mut self,
        manifest: &bald_input_cache_manifest::Plan,
        rename: &CacheRenamePlan,
        entries: &[(usize, Vec<u8>)],
        revision: Option<std::num::NonZeroU128>,
    ) -> Option<ReadyToSeal<'c>> {
        let tx = &mut self.0;
        manifest.write(&tx.file).ok()?;
        let mut valid = rename.writes.iter().all(|(at, path)| tx.write(*at, path.as_bytes()));
        valid &= rename.key_checks.iter().all(|&(at, check)| tx.write(at, &check.to_le_bytes()));
        valid &= entries.iter().all(|(at, bytes)| tx.write(*at, bytes));
        valid &= tx.write_header(&CacheHeader::rename_args_hash_patch(rename.rename_args_hash));
        valid &= tx.write_header(&CacheHeader::args_hash_patch(rename.args_hash));
        valid.then_some(ReadyToSeal(self.0))?.with_elf_state(revision)
    }

    pub fn repair_notes(mut self, repairs: &[(usize, Vec<u8>)]) -> Option<RepairedNotes<'c>> {
        self.0.map_for(repairs.len());
        let mut valid = true;
        for (at, bytes) in repairs {
            valid &= self.0.write(*at, bytes);
        }
        valid &= self.0.reseal_notes();
        self.0.unmap();
        valid.then_some(RepairedNotes(self.0))
    }
}

impl<'c> RepairedNotes<'c> {
    pub fn prepare_pe(
        mut self,
        manifest: Option<&bald_input_cache_manifest::Plan>,
        revision: bald_input_cache_format::PeRevision,
        rename_args_hash: u64,
        args_hash: u64,
    ) -> io::Result<ReadyToSeal<'c>> {
        if let Some(plan) = manifest {
            plan.write(&self.0.file)?;
        }
        if self.0.write_header(&CacheHeader::code_root_patch(bald_input_cache_format::CodeRoot::pe_revision(revision)))
            && self.0.write_header(&CacheHeader::rename_args_hash_patch(rename_args_hash))
            && self.0.write_header(&CacheHeader::args_hash_patch(args_hash))
        {
            Ok(ReadyToSeal(self.0))
        } else {
            Err(io::Error::other("the relink cache cannot be updated"))
        }
    }
}
