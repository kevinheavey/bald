//! Only the three name spaces consumed by the linker participate in validation.
use crate::object::Object;
use anyhow::{Result, bail};
use bald_wasm_binary::debug_names::{DebugNames, DebugNamesBuilder};

#[derive(Clone, Copy)]
#[repr(u8)]
pub(super) enum DebugNameKind {
    Function = 1,
    Global = 7,
    Data = 9,
}
impl DebugNameKind {
    pub(super) fn from_byte(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Function),
            7 => Some(Self::Global),
            9 => Some(Self::Data),
            _ => None,
        }
    }
}
#[derive(Default)]
pub(super) struct Names<'a>(DebugNamesBuilder<'a>);
impl<'a> Names<'a> {
    pub(super) fn reserve(&mut self, count: usize) {
        self.0.reserve(count);
    }
    pub(super) fn insert(&mut self, kind: DebugNameKind, index: u32, name: &'a str) -> Option<&'a str> {
        self.0.insert((kind as u8, index), name)
    }
    pub(super) fn finish(self, object: &Object<'_>) -> Result<DebugNames<'a>> {
        // Keep the minimum failing key independent of sparse or ordered storage.
        if let Some(&(kind, index)) = self
            .0
            .keys()
            .filter(|&&(tag, index)| {
                let count = match DebugNameKind::from_byte(tag) {
                    Some(DebugNameKind::Function) => object.imports.len() + object.functions.len(),
                    Some(DebugNameKind::Global) => object.globals.len() + object.defined_globals.len(),
                    Some(DebugNameKind::Data) => object.data.len(),
                    None => return true,
                };
                index as usize >= count
            })
            .min()
        {
            bail!("invalid name index {index} in subsection {kind}");
        }
        Ok(self.0.finish())
    }
}
