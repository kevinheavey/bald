//! Loader-time address fixups for position-independent libraries and executables.
use bald_wasm_binary::binary::{Pointer, uint};

type Checked<T> = Result<T, std::num::TryFromIntError>;

#[derive(Clone, Copy)]
pub enum Address {
    Absolute(u64),
    BasePlus { global: u32, offset: u64 },
    GotPlus { global: u32, offset: u64 },
}
impl Address {
    pub fn emit(&self, body: &mut Vec<u8>, memory64: bool) -> Checked<()> {
        let (base, offset) = match *self {
            Self::Absolute(offset) => (None, offset),
            Self::BasePlus { global, offset } | Self::GotPlus { global, offset } => (Some(global), offset),
        };
        if let Some(global) = base {
            body.push(0x23);
            uint(body, global);
            if matches!(self, Self::GotPlus { offset: 0, .. }) {
                return Ok(());
            }
        }
        Pointer::checked(offset, memory64)?.instruction(body);
        if base.is_some() {
            body.push(if memory64 { 0x7c } else { 0x6a });
        }
        Ok(())
    }
}
/// Recompute from symbols and addends, so repeated application is idempotent.
/// Store addresses are relative to global `base` (`__memory_base`), or
/// absolute without one.
pub fn apply_relocations(
    globals: &[(u32, Address)],
    stores: &[(u64, Address)],
    base: Option<u32>,
    memory64: bool,
) -> Checked<Vec<u8>> {
    let mut body = vec![0]; // no locals
    for (index, value) in globals {
        value.emit(&mut body, memory64)?;
        body.push(0x24); // global.set
        uint(&mut body, *index);
    }
    emit_stores(&mut body, stores, base, memory64)?;
    body.push(0x0b);
    Ok(body)
}

pub fn emit_stores(body: &mut Vec<u8>, stores: &[(u64, Address)], base: Option<u32>, memory64: bool) -> Checked<()> {
    for (offset, value) in stores {
        // As in wasm-ld, the store's address is its offset, then the base.
        Pointer::checked(*offset, memory64)?.instruction(body);
        if let Some(base) = base {
            body.push(0x23); // global.get
            uint(body, base);
            body.push(if memory64 { 0x7c } else { 0x6a }); // pointer add
        }
        value.emit(body, memory64)?;
        body.push(if memory64 { 0x37 } else { 0x36 }); // pointer store
        uint(body, 2); // As in wasm-ld, an alignment hint of 4 bytes either way.
        uint(body, 0);
    }
    Ok(())
}

#[test]
fn only_got_omits_zero_addend() {
    for wide in [false, true] {
        let mut body = Vec::new();
        Address::GotPlus { global: 2, offset: 0 }.emit(&mut body, wide).unwrap();
        assert_eq!(body, [0x23, 2]);
        body.clear();
        Address::BasePlus { global: 2, offset: 0 }.emit(&mut body, wide).unwrap();
        assert_eq!(body, [0x23, 2, if wide { 0x42 } else { 0x41 }, 0, if wide { 0x7c } else { 0x6a }]);
    }
}
