//! `.symtab` records of private definitions (`bald_resolve_private`): rows
//! with no `Global` that the output still lists as global symbols. Each is
//! written as resolution would write the global it would have had, from a
//! stand-in `Global` holding its definition, binding and visibility.
use anyhow::Result;
use bald_elf_types::STB_WEAK;
use bald_input_types::{FileRef, InputSymbolId};
use bald_layout_assign_values::{FastGlobalOut, GlobalOut, GlobalRecords, GlobalResolveContext};
use bald_resolve_types::{Definition, Global, RANK_STRONG, RANK_WEAK, Resolution};
use rayon::prelude::*;

/// Each private definition's record, in file order and, within a file, in
/// symbol order, so the order is the same at every thread count. Empty
/// without a `.symtab` (`emit`) or unless the link may have private
/// definitions.
pub fn records<'link>(
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    context: &GlobalResolveContext<'_, 'link>,
    emit: bool,
) -> Result<Vec<GlobalOut<'link>>> {
    if !emit || !bald_env::private_defs() {
        return Ok(Vec::new());
    }
    let per_file: Vec<Result<Vec<GlobalOut<'link>>>> = (files.par_iter().zip(&resolution.file_globals).enumerate())
        .map(|(file, (object, slots))| {
            let mut records = Vec::new();
            for (row, _) in slots.iter().enumerate().filter(|(_, slot)| bald_resolve_private::is_private(**slot)) {
                let index = object.first_global + row;
                let symbol = &object.symbols[index];
                let mut global = Global::undefined(object.sym_name(symbol));
                global.def = Definition::Section(InputSymbolId::from_usize_unchecked(file, index));
                global.rank = if symbol.binding() == STB_WEAK { RANK_WEAK } else { RANK_STRONG };
                global.visibility = symbol.st_other & 3;
                // The index only names an IFUNC's slot, and no private
                // definition is an IFUNC.
                let unnumbered = bald_resolve_private::PRIVATE.index();
                records.extend(context.resolve_general(unnumbered, &mut global)?);
            }
            Ok(records)
        })
        .collect();
    let mut all = Vec::new();
    for records in per_file {
        all.extend(records?);
    }
    Ok(all)
}

/// Append `private` after the resolution's records; `order`, when it lists
/// the records (not empty), lists them too.
pub fn append<'link>(records: &mut GlobalRecords<'link>, order: &mut Vec<usize>, private: Vec<GlobalOut<'link>>) {
    let first = match records {
        GlobalRecords::General(records) => records.len(),
        GlobalRecords::Fast(records) => records.len(),
    };
    let count = private.len();
    match records {
        GlobalRecords::General(records) => records.extend(private.into_iter().map(Some)),
        GlobalRecords::Fast(records) => records
            .extend(private.into_iter().map(|record| Some(FastGlobalOut { symbol: record.symbol, name: record.name }))),
    }
    if !order.is_empty() {
        order.extend(first..first + count);
    }
}
