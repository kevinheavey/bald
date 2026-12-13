//! Restrict archive selection to cases where dynamic objects cannot change
//! the ordered static pulls. The client checker still owes all DSO binding,
//! as-needed, symbol-version and loader obligations.
use crate::{Error, Error::Unsupported, Input, Mode, Name, Object, Operand};
use object::elf;
use std::collections::BTreeSet;

pub struct Selection<'a> {
    pub objects: Vec<&'a [u8]>,
    /// Indices into the ordered argument list, retaining repeated libraries.
    pub shared: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Scope<'a> {
    indices: Vec<usize>,
    defined: BTreeSet<Name<'a>>,
    undefined: BTreeSet<Name<'a>>,
}

pub fn select<'a>(mode: Mode, inputs: &[Input<'a>], entry: Option<&'a [u8]>) -> Result<Selection<'a>, Error> {
    let mut scope = Scope::default();
    let objects = crate::ordered(mode, inputs, entry, Some(&mut scope))?;
    Ok(Selection { objects, shared: scope.indices })
}

impl<'a> Scope<'a> {
    pub(super) fn record(&mut self, i: usize, input: &Input<'a>) -> Result<(), Error> {
        if input.whole_archive || !input.thin.is_empty() {
            return Err(Unsupported("unexpected archive state on shared library".into()));
        }
        let dso = bald_validate_elf::parse_pie(input.bytes).map_err(|e| Unsupported(e.to_string()))?;
        if input.native_only {
            crate::require_native(&dso)?;
        }
        let mut tables = dso.sections.iter().filter(|s| s.kind == elf::SHT_DYNSYM);
        let invalid = || Unsupported("expected one ordinary dynamic symbol table".into());
        let symbols = tables.next().ok_or_else(invalid)?;
        let strings = dso.sections.get(symbols.link).filter(|s| s.kind == elf::SHT_STRTAB).ok_or_else(invalid)?;
        if tables.next().is_some() || symbols.data.get(..24) != Some(&[0; 24]) || strings.data.first() != Some(&0) {
            return Err(invalid());
        }
        // Overapproximate both sets: even weak, hidden or versioned symbols
        // count as possible conflicts. ELF64 widths are checked by parse_pie.
        let entries = object::pod::slice_from_all_bytes::<elf::Sym64<object::LittleEndian>>(symbols.data)
            .map_err(|_| invalid())?;
        for symbol in &entries[1..] {
            let at = symbol.st_name.get(object::LittleEndian) as usize;
            let tail = strings.data.get(at..).ok_or_else(invalid)?;
            let end = tail.iter().position(|&b| b == 0).ok_or_else(invalid)?;
            let name = &tail[..end];
            if name.contains(&b'@') {
                return Err(Unsupported("version suffix in raw DSO symbol name".into()));
            }
            if symbol.st_shndx.get(object::LittleEndian) == elf::SHN_UNDEF {
                self.undefined.insert(name);
            } else {
                self.defined.insert(name);
            }
        }
        self.indices.push(i);
        Ok(())
    }

    pub(super) fn check(&self, operands: &[Operand], objects: &[Object<'a>], selected: &[usize]) -> Result<(), Error> {
        let Some(&first) = self.indices.first() else {
            return Err(Unsupported("no explicit shared library".into()));
        };
        let chosen: BTreeSet<_> = selected.iter().copied().collect();
        for (pos, operand) in operands.iter().enumerate() {
            for i in operand.objects.clone() {
                let obj = &objects[i];
                if operand.lazy && obj.definitions.iter().any(|(name, _)| self.undefined.contains(name)) {
                    return Err(Unsupported("DSO reference could cause an archive pull".into()));
                }
                if !chosen.contains(&i) {
                    continue;
                }
                // A late reference might change an earlier --as-needed decision.
                // Permit trailing CRT definitions only when no DSO can bind them.
                if pos > first
                    && (operand.lazy
                        || !obj.demands.is_empty()
                        || obj.tls.iter().any(|(name, _)| self.defined.contains(name) || self.undefined.contains(name)))
                {
                    return Err(Unsupported("nonisolated input after shared library".into()));
                }
                if operand.lazy && obj.definitions.iter().any(|(name, _)| self.defined.contains(name)) {
                    return Err(Unsupported("archive pull competes with a shared definition".into()));
                }
            }
        }
        Ok(())
    }
}
