//! LLVM reads a table its own producer wrote without checking any of it.
use anyhow::{Result, ensure};
use bald_llvm_irsymtab::{bitstream, has_symbol_layout, range, word};

/// Fail when LLVM could read outside the symbol table of bitcode `data`.
/// Run this before LLVM opens a file as an LTO input. A layout this
/// does not know is one LLVM rebuilds.
pub fn check(data: &[u8]) -> Result<()> {
    let tables = bitstream::extract(data)?;
    ensure!(
        !has_symbol_layout(tables.symbols) || is_sound(tables.symbols, tables.strings),
        "malformed LLVM symbol table"
    );
    Ok(())
}

/// Whether every range, string and index of `table` is in bounds.
pub fn is_sound(table: &[u8], strings: &[u8]) -> bool {
    let check = || -> Result<()> {
        // storage::Module {Begin, End, UncBegin}; storage::Comdat {Name,
        // SelectionKind}; storage::Symbol {Name, IRName, ComdatIndex, Flags};
        // storage::Uncommon {CommonSize, CommonAlign,
        // COFFWeakExternFallbackName, SectionName}.
        let modules = range::<12, 12>(table, table)?;
        let comdats = range::<20, 12>(table, table)?;
        let symbols = range::<28, 24>(table, table)?.as_chunks::<24>().0;
        let uncommons = range::<36, 24>(table, table)?.as_chunks::<24>().0;
        // TargetTriple, SourceFileName and COFFLinkerOpts.
        range::<44, 1>(table, strings)?;
        range::<52, 1>(table, strings)?;
        range::<60, 1>(table, strings)?;
        for library in range::<68, 8>(table, table)?.as_chunks::<8>().0 {
            range::<0, 1>(library, strings)?;
        }
        for comdat in comdats.as_chunks::<12>().0 {
            range::<0, 1>(comdat, strings)?;
        }
        // LLVM takes the next uncommon record at each symbol that says it has
        // one, from the first of all or the first of the symbol's module.
        let mut modules = modules.as_chunks::<12>().0.iter();
        let (mut end, mut used) = (0, 0);
        for index in 0..=symbols.len() {
            while index == end
                && let Some(module) = modules.next()
            {
                ensure!(word(module, 0)? == end && word(module, 8)? == used, "module out of order");
                let next = word(module, 4)?;
                ensure!((end..=symbols.len()).contains(&next), "module out of range");
                end = next;
            }
            let Some(symbol) = symbols.get(index) else { break };
            range::<0, 1>(symbol, strings)?;
            range::<8, 1>(symbol, strings)?;
            let comdat = word(symbol, 16)?;
            ensure!(comdat == u32::MAX as usize || comdat < comdats.len() / 12, "COMDAT index out of range");
            used += word(symbol, 20)? >> 2 & 1;
        }
        ensure!(used <= uncommons.len(), "too few uncommon records");
        for uncommon in uncommons {
            range::<8, 1>(uncommon, strings)?;
            range::<16, 1>(uncommon, strings)?;
        }
        Ok(())
    };
    check().is_ok()
}
