//! The symbol tables debug sections read under `--wrap` (GNU PR 16910).
//!
//! `--wrap foo` sends references to `foo` to `__wrap_foo`, but a debug
//! section's reference to `foo` describes `foo` itself (a compile unit's
//! `DW_AT_low_pc`), so it keeps resolving to `foo`. Only the files with such
//! a reference get a second value table, which relocation application picks
//! per non-allocated section; links without `--wrap` build nothing.

use bald_input_types::SymbolValue;
use bald_layout_assign_locals::{FileSymbolContext, global_slot};
use bald_layout_types::DebugTables;
use rayon::iter::ParallelIterator;

/// Copies of the per-file `values` and `symbol_flags` tables with every
/// slot in `resolution.debug_unwraps` resolved to the unwrapped global, or
/// None when there are none.
pub fn tables<'link>(
    par: &bald_par::Par,
    context: &FileSymbolContext<'_, 'link, '_>,
    values: &[&'link [SymbolValue]],
    symbol_flags: &[&'link [u8]],
) -> Option<Box<DebugTables<'link>>> {
    let unwraps = &context.resolution.debug_unwraps;
    if unwraps.is_empty() {
        return None;
    }
    let wide =
        context.prep.arch == bald_elf_types::Arch::X86_64 && !context.layout.synthetic.got.no_relaxable_addresses;
    let files: Vec<_> = unwraps.chunk_by(|a, b| a.file == b.file).collect();
    // Each file's tables are copied whole for a few changed slots.
    let copies: Vec<(usize, &'link [SymbolValue], &'link [u8])> = (par.iter(&files))
        .map(|file_unwraps| {
            let file_index = file_unwraps[0].file as usize;
            let object = context.files[file_index];
            let file_values = context.storage.with_arena(|arena| arena.copy_slice(values[file_index]));
            let file_flags = context.storage.with_arena(|arena| arena.copy_slice(symbol_flags[file_index]));
            for unwrap in *file_unwraps {
                let index = object.first_global + unwrap.offset as usize;
                let (value, flags) = match unwrap.real {
                    Some(real) => {
                        let symbol_type = object.symbols[index].sym_type();
                        let slot = (file_index, object);
                        if wide {
                            global_slot::<true, true>(context, slot, index, real, (symbol_type, false))
                        } else {
                            global_slot::<false, true>(context, slot, index, real, (symbol_type, false))
                        }
                    }
                    // Nothing defines or names the real symbol: an undefined
                    // reference, written as zero.
                    None => (SymbolValue::ZERO, bald_input_types::symbol_flags::UNBOUND_IMPORT),
                };
                file_values[index] = value;
                file_flags[index] = flags;
            }
            (file_index, &*file_values, &*file_flags)
        })
        .collect();
    let (mut debug_values, mut debug_flags) = (values.to_vec(), symbol_flags.to_vec());
    for (file, values, flags) in copies {
        debug_values[file] = values;
        debug_flags[file] = flags;
    }
    Some(Box::new(DebugTables { values: debug_values, symbol_flags: debug_flags }))
}
