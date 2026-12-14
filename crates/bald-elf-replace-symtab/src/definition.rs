use bald_elf_replace_elf::Symbol;
use bald_elf_types::{STB_LOCAL, STT_FILE, STT_FUNC, STT_SECTION, STT_TLS};

/// A definition whose section is live and whose name this owner supplies.
pub(super) struct Definition<'a> {
    symbol: Symbol,
    pub name: &'a [u8],
    value: u64,
    base: u64,
}

pub(super) fn locate<'a>(
    symbol: Symbol,
    addresses: &[Option<u64>],
    live: &[bool],
    name: impl FnOnce() -> &'a [u8],
    pin: impl FnOnce(&[u8]) -> Option<u64>,
) -> Result<Option<Definition<'a>>, &'static str> {
    if !symbol.in_section() || matches!(symbol.kind(), STT_FILE | STT_SECTION) {
        return Ok(None);
    }
    let section = symbol.shndx as usize;
    let Some(base) = addresses.get(section).copied().flatten() else {
        return Ok(None);
    };
    if !*live.get(section).ok_or("a placed symbol has no liveness record")? {
        return Ok(None);
    }
    let name = name();
    if name.is_empty() || name.starts_with(b".L") {
        return Ok(None);
    }
    let value = if symbol.binding() == STB_LOCAL {
        base.checked_add(symbol.value).ok_or("a local symbol's address overflows")?
    } else {
        let Some(value) = pin(name) else { return Ok(None) };
        value
    };
    Ok(Some(Definition { symbol, name, value, base }))
}

impl Definition<'_> {
    /// A moved function keeps its exported address. Only the forwarding
    /// jump occupies that entry. The ordinary symbol describes the full
    /// implementation at its new address, where a debugger should stop.
    pub(super) fn rows(
        &self,
        offset: u32,
        thunk_size: u64,
        section_of: impl Fn(u64) -> u32,
        tls_location: impl FnOnce(u64) -> Result<(u64, u32), &'static str>,
    ) -> Result<(Symbol, Symbol), &'static str> {
        let symbol = self.symbol;
        let tls = symbol.kind() == STT_TLS;
        let (value, shndx) = if tls { tls_location(self.value)? } else { (self.value, section_of(self.value)) };
        let mut exported = Symbol { name: offset, value, shndx, ..symbol };
        let mut entry = exported;
        if !tls && symbol.binding() != STB_LOCAL {
            let body = self.base.checked_add(symbol.value).ok_or("a global symbol's address overflows")?;
            if value != body {
                entry.value = body;
                entry.shndx = section_of(body);
                if symbol.kind() == STT_FUNC {
                    exported.size = thunk_size;
                }
            }
        }
        Ok((entry, exported))
    }
}

#[cfg(kani)]
mod proofs;
