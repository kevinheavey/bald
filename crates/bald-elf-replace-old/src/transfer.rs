//! Transfer a single function entry when its archive member is retired.
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::Old;
use bald_elf_replace_state::State;
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, STB_GLOBAL, STT_FUNC};

pub struct Transfer {
    key: String,
    name: Vec<u8>,
    address: u64,
    size: u64,
}

impl Transfer {
    /// Only an exclusively owned entry can be handed to another object.
    /// Its entire function stays in the same range, so old callers remain valid.
    pub fn function(old: &Old, retired: &Object<'_>, name: &[u8], received: (&Old, &Object<'_>, &str)) -> Option<Self> {
        let (prior, received, key) = received;
        if !std::ptr::eq(retired.elf.data, bald_elf_replace_object::empty())
            || !old.held.is_empty()
            || !old.folded.is_empty()
            || !old.tls.is_empty()
            || !prior.globals.is_empty()
            || !prior.ranges.is_empty()
            || !prior.held.is_empty()
            || !prior.folded.is_empty()
            || !prior.tls.is_empty()
        {
            return None;
        }
        let pin = old.globals.get(name)?;
        let &[(start, size, true)] = old.ranges.as_slice() else { return None };
        let sole = old.globals.len() == 1 && old.present.is_none();
        let strong = pin.function && !pin.shared && !pin.weak;
        if !sole || !strong || pin.address != start || size == 0 || pin.room < size {
            return None;
        }
        let mut globals = received.symbols.iter().enumerate().filter(|(_, s)| s.binding() != 0 && s.in_section());
        let (i, symbol) = globals.next()?;
        let section = received.elf.sections.get(symbol.shndx as usize)?;
        if globals.next().is_some()
            || received.symbol_name(i) != name
            || symbol.binding() != STB_GLOBAL
            || symbol.kind() != STT_FUNC
            || symbol.visibility() != 0
            || symbol.value != 0
            || symbol.size != size
            || section.size != size
            || section.flags != SHF_ALLOC | SHF_EXECINSTR
        {
            return None;
        }
        Some(Self { key: key.into(), name: name.into(), address: start, size })
    }

    /// Validate the new owner's published range and both meanings of its
    /// function address. No second placed owner may still claim any byte.
    pub fn published(&self, state: &State) -> bool {
        let mut found = false;
        for object in &state.objects {
            if object.key == self.key {
                if found || object.ranges != [(self.address, self.size, true)] || !object.tls.is_empty() {
                    return false;
                }
                let mut names = object.names.iter().filter(|n| n.name == self.name);
                found = names.next().is_some_and(|n| {
                    n.address.0 == self.address && n.body.0 == self.address && n.function && !n.weak && !n.shared
                }) && names.next().is_none();
                if !found {
                    return false;
                }
            } else if object.names.iter().any(|n| n.name == self.name)
                || object.ranges.iter().any(|&(start, size, _)| {
                    bald_elf_replace_spans::ranges_overlap((start, size), (self.address, self.size))
                })
            {
                return false;
            }
        }
        found
    }
}
