use super::{Image, Import};
use bald_elf_replace_elf::Symbol;
use bald_elf_replace_image_dynamic::Definition;
use bald_par::Par;
use rustc_hash::{FxHashMap, FxHashSet};

impl<'a> Image<'a> {
    pub(super) fn copy_definitions(&self, par: &Par) -> Result<&[Definition<'a>], String> {
        // Read outside the cell: the relocations may be read on every core.
        self.copied
            .get_or_init(par, |par| {
                let copy = self.machine.unwrap_or(bald_elf_replace_arch::Machine::X86_64).kinds().copy;
                bald_elf_replace_image_dynamic::copy_definitions(par, &self.elf, self.dynsym, copy)
            })
            .as_deref()
            .map_err(Clone::clone)
    }

    /// The names of the shared-library variables the image holds copies of.
    pub fn copied_names(&self, par: &bald_par::Par) -> Result<Vec<&'a [u8]>, String> {
        Ok(self.copy_definitions(par)?.iter().map(|definition| definition.name).collect())
    }

    /// These definitions still import DSO data: retain version and last-use
    /// checks even though their relocation targets are executable addresses.
    pub fn copied_imports(&self, par: &Par, names: &FxHashSet<&[u8]>) -> Result<FxHashMap<Vec<u8>, Import>, String> {
        let mut found = FxHashMap::default();
        for d in self.copy_definitions(par)? {
            if names.contains(d.name) {
                found.insert(d.name.to_vec(), Import { index: d.index, address: d.symbol.value, ..Import::default() });
            }
        }
        Ok(found)
    }

    pub(super) fn add_copied_globals(
        &self,
        par: &Par,
        names: &FxHashSet<&[u8]>,
        found: &mut FxHashMap<Vec<u8>, Option<Symbol>>,
    ) {
        if found.len() == names.len() {
            return;
        }
        let (Some(table), Some(symbols), Ok(definitions)) =
            (self.symtab, self.symbols_in(par), self.copy_definitions(par))
        else {
            return;
        };
        for d in definitions {
            if !names.contains(d.name) || found.contains_key(d.name) {
                continue;
            }
            let Ok(Some(version)) = self.import_version(d.index) else {
                continue;
            };
            let mut decorated = d.name.to_vec();
            decorated.push(b'@');
            decorated.extend_from_slice(version);
            let mut alias = None;
            for &symbol in symbols {
                if self.elf.symbol_name(table, symbol) == Some(decorated.as_slice()) {
                    let matches = (symbol.info, symbol.other, symbol.shndx, symbol.value, symbol.size)
                        == (d.symbol.info, d.symbol.other, d.symbol.shndx, d.symbol.value, d.symbol.size);
                    alias = Some(if alias.is_none() && matches { Some(symbol) } else { None });
                }
            }
            if let Some(symbol) = alias {
                found.insert(d.name.to_vec(), symbol);
            }
        }
    }
}
