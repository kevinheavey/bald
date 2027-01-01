//! Storage for the file symbol tables during planning and final assignment.
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, SymbolValue};

/// A disposable layout computes local addresses on demand. All eligible
/// files can share prefixes of the same two immutable zero-filled slices.
#[derive(Clone, Copy)]
pub struct Deferred<'link> {
    values: &'link [SymbolValue],
    flags: &'link [u8],
}

impl<'link> Deferred<'link> {
    pub fn new(storage: &'link LinkStorage, files: &[FileRef<'_>]) -> Self {
        let count = files.iter().map(|object| object.symbols.len()).max().unwrap_or(0);
        Self { values: storage.slice_sparse_prefault(count), flags: storage.slice_sparse_prefault(count) }
    }

    #[inline]
    pub fn prefix(self, n: usize) -> (&'link [SymbolValue], &'link [u8]) {
        (&self.values[..n], &self.flags[..n])
    }
}

/// The machines whose links delete instruction bytes and lay out again
/// until the deletions settle (RISC-V and LoongArch), and whose objects are
/// mostly assembler temporaries.
#[inline]
pub fn relaxing_machine(machine: u16) -> bool {
    machine == bald_elf_types::EM_RISCV || machine == bald_elf_types::EM_LOONGARCH
}

/// Reserve a small file's worth plus a fraction of the locals. Most
/// section symbols and temporary labels have no output record. AArch64
/// keeps many mapping symbols too. If the file needs more, one count of
/// the remaining names suffices for the rest of the records.
#[inline]
pub fn record_capacity(names: bool, machine: u16, count: usize) -> usize {
    if !names {
        return count;
    }
    let initial = match machine {
        bald_elf_types::EM_X86_64 => 12 + count / 8,
        bald_elf_types::EM_AARCH64 => 12 + (count / 8) * 3,
        _ if relaxing_machine(machine) => 64,
        _ => count,
    };
    initial.min(count)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_elf_types::{EM_AARCH64, EM_RISCV, EM_X86_64};

    #[test]
    fn small_records_fit_and_sparse_inputs_reserve_less() {
        for machine in [EM_X86_64, EM_AARCH64, EM_RISCV] {
            for n in 0..=12 {
                assert_eq!(record_capacity(true, machine, n), n);
            }
            assert!(record_capacity(true, machine, 1024) < 512);
            assert_eq!(record_capacity(false, machine, 1024), 1024);
        }
    }

    #[test]
    fn planning_prefixes_share_backing_and_preserve_file_lengths() {
        let storage = bald_input_storage::LinkStorage::new();
        let tables = Deferred { values: storage.slice_sparse_prefault(17), flags: storage.slice_sparse_prefault(17) };
        let (values, flags) = tables.prefix(17);
        for n in [0, 3, 17] {
            let (file_values, file_flags) = tables.prefix(n);
            assert_eq!(file_values.as_ptr(), values.as_ptr());
            assert_eq!(file_flags.as_ptr(), flags.as_ptr());
            assert_eq!(file_values, &[SymbolValue::ZERO; 17][..n]);
            assert_eq!(file_flags, &[0; 17][..n]);
        }
    }
}
