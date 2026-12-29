//! The rows of the export section, and the globals that hold exported addresses.
use anyhow::{Result, bail};
use bald_wasm_binary::binary::Pointer;

/// The name of an export, the kind of thing and its index.
pub(crate) type Row = (String, u8, u32);
/// A packed type and an initial value.
pub(crate) type Global = (u32, Vec<u8>);

/// How the module's own globals hold addresses.
#[derive(Clone, Copy)]
pub(crate) struct Addresses {
    /// The imported globals, which come first.
    pub imported: u32,
    pub pointer_type: u8,
    pub memory64: bool,
    pub tls_base: u64,
}

impl Addresses {
    /// Add a constant with an address, and return its index.
    #[inline(always)]
    pub(crate) fn constant(self, globals: &mut Vec<Global>, address: u64) -> Result<u32, std::num::TryFromIntError> {
        let id = self.imported + globals.len() as u32;
        let mut init = Vec::new();
        Pointer::checked(address, self.memory64)?.expression(&mut init);
        globals.push((u32::from(self.pointer_type), init));
        Ok(id)
    }
}

/// A symbol to export. Its value is an address or an index.
pub(crate) struct Exported {
    pub kind: u8,
    pub tls: bool,
    pub value: u64,
    /// The function that runs constructors around this one.
    pub wrapper: Option<u32>,
}

#[cold]
fn too_wide(name: &str) -> anyhow::Error {
    anyhow::anyhow!("export {name} address does not fit wasm32")
}

/// Export a symbol by its kind.
#[inline]
pub(crate) fn symbol(
    name: String,
    symbol: Exported,
    addresses: Addresses,
    globals: &mut Vec<Global>,
    rows: &mut Vec<Row>,
) -> Result<()> {
    let Exported { kind, tls, value, wrapper } = symbol;
    match kind {
        0 => rows.push((name, 0, wrapper.unwrap_or(value.try_into()?))),
        1 => {
            // As in wasm-ld, TLS exports are offsets from __tls_base,
            // with or without a per-thread TLS block.
            let value = if tls { value.wrapping_sub(addresses.tls_base) } else { value };
            let Ok(id) = addresses.constant(globals, value) else { return Err(too_wide(&name)) };
            rows.push((name, 3, id));
        }
        2 => rows.push((name, 3, value.try_into()?)),
        4 => rows.push((name, 4, value.try_into()?)),
        5 => rows.push((name, 1, value.try_into()?)),
        _ => bail!("unsupported export {name}"),
    }
    Ok(())
}
