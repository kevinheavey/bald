//! Native archive demand follows the bitcode file's serialized linker-symbol order.
use bald_llvm_irsymtab::SymbolKind;
use bald_llvm_lto_types::ModuleMetadata;
use bald_pe_command_symbols::summary::COMDAT_SECTION;
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Bindings {
    pub weak: Vec<FxHashSet<Vec<u8>>>,
    /// Latest input module defining each non-COMDAT weak IR symbol.
    pub weak_winners: FxHashMap<Vec<u8>, usize>,
    pub strong: FxHashSet<Vec<u8>>,
    pub strong_positions: FxHashMap<Vec<u8>, usize>,
    /// First real IR definition of a native weak name, before combined codegen.
    pub definition_positions: FxHashMap<Vec<u8>, usize>,
}
/// Collect original IR strength before codegen turns interposable probe
/// definitions into COFF weak externals with private fallback COMDATs.
pub fn bindings<'a>(
    modules: impl Iterator<Item = anyhow::Result<&'a ModuleMetadata>>,
    positions: &[usize],
    native_weak: impl Iterator<Item = &'a [u8]>,
) -> anyhow::Result<Bindings> {
    let modules = modules.collect::<anyhow::Result<Vec<_>>>()?;
    // Weak winners and strong overrides must describe the same modules.
    anyhow::ensure!(modules.len() == positions.len(), "PE LTO needs one command position per module");
    let native_weak: FxHashSet<_> = native_weak.collect();
    let mut result = Bindings {
        weak: Vec::new(),
        weak_winners: FxHashMap::default(),
        strong: FxHashSet::default(),
        strong_positions: FxHashMap::default(),
        definition_positions: FxHashMap::default(),
    };
    for (index, (module, &position)) in modules.iter().zip(positions).enumerate() {
        let mut weak = FxHashSet::default();
        for (name, flags) in &module.symbols {
            if native_weak.contains(name.as_slice()) && matches!(flags & 0x700, 0x100 | 0x200 | 0x300) {
                result
                    .definition_positions
                    .entry(name.clone())
                    .and_modify(|old| *old = (*old).min(position))
                    .or_insert(position);
            }
            if !native_weak.is_empty()
                && native_weak.contains(name.as_slice())
                && (flags & 0x700 == 0x100 || flags & 0x700 == 0x300 && flags & 0x4000 != 0)
            {
                result.strong_positions.entry(name.clone()).or_insert(position);
            }
            if flags & 0x700 == 0x300 && flags & 0x4000 == 0 {
                weak.insert(name.clone());
                result
                    .weak_winners
                    .entry(name.clone())
                    .and_modify(|winner| {
                        if (position, index) > (positions[*winner], *winner) {
                            *winner = index;
                        }
                    })
                    .or_insert(index);
            }
        }
        result.weak.push(weak);
    }
    // Ordinary COMDAT-only links need no new strong-name table. In links
    // with weak defaults, retain only strong names that can replace one.
    let names: FxHashSet<_> = result.weak.iter().flat_map(|names| names.iter().map(Vec::as_slice)).collect();
    if !names.is_empty() {
        for module in modules {
            for (name, flags) in &module.symbols {
                if (flags & 0x700 == 0x100 || flags & 0x700 == 0x300 && flags & 0x4000 != 0)
                    && names.contains(name.as_slice())
                {
                    result.strong.insert(name.clone());
                }
            }
        }
    }
    Ok(result)
}

/// Supported tables contain global linker names with target decoration applied.
/// Fall back to LLVM reconstruction when this reader cannot interpret the table.
pub fn ordered(bytes: &[u8]) -> Option<Vec<(&[u8], i16, u32)>> {
    let symbols = bald_llvm_irsymtab::map_symbols(bytes, |(name, kind), _, comdat| {
        let section = match kind {
            SymbolKind::Undefined | SymbolKind::WeakUndefined | SymbolKind::Common => 0,
            SymbolKind::Defined | SymbolKind::WeakDefined if comdat => COMDAT_SECTION,
            SymbolKind::Defined | SymbolKind::WeakDefined => 1,
        };
        (name, section, u32::from(kind == SymbolKind::Common))
    });
    symbols.map(|(symbols, _)| symbols)
}
