//! LLVMgold's LLD section policy, confined to linker metadata in codegen views.
mod common;
mod reader;
use anyhow::Result;
use bald_llvm_irsymtab::{bitstream, sections};
use reader::Reader;
use rustc_hash::FxHashSet;
use std::sync::Arc;

use bald_lto_control::Control;
pub struct Policy {
    plugin: String,
    reader: Option<Reader>,
    roots: FxHashSet<Vec<u8>>,
    pub needed: bool,
}
impl Policy {
    pub fn from_options(plugin: &str, options: &[String], _final_link: bool) -> Option<Box<Self>> {
        options.iter().any(|s| Control::is(s, &[bald_lto_control::ControlKind::SectionPolicy])).then(|| {
            Box::new(Self {
                plugin: plugin.to_owned(),
                reader: None,
                roots: (options.iter())
                    .filter_map(|s| match Control::parse(s) {
                        Some(Control::UsedSection(section)) => Some(section.as_bytes().to_vec()),
                        _ => None,
                    })
                    .collect(),
                needed: false,
            })
        })
    }
    pub fn set_roots(&mut self, roots: &[String]) {
        self.roots = roots.iter().map(|s| s.as_bytes().to_vec()).collect();
    }
    pub fn prepare(&mut self, data: &[u8]) -> Result<()> {
        if !bitcode(data) {
            return Ok(());
        }
        let tables = bitstream::extract(data)?;
        self.needed |= match sections::has_c_identifier(tables.symbols, tables.strings)? {
            Some(found) => found,
            None => bitstream::has_c_identifier_section(data)?,
        };
        Ok(())
    }
    /// The module to compile in place of `data`, if its metadata must change.
    pub fn codegen(&mut self, data: &[u8]) -> Result<Option<Arc<[u8]>>> {
        if !self.needed || !bitcode(data) {
            return Ok(None);
        }
        let original = bitstream::extract(data)?;
        match sections::has_c_identifier(original.symbols, original.strings)? {
            Some(false) => return Ok(None),
            Some(true)
                if !sections::has_unreferenced(original.symbols, original.strings, |section| {
                    self.roots.contains(section)
                })? =>
            {
                return Ok(None);
            }
            None if !bitstream::has_c_identifier_section(data)? => return Ok(None),
            _ => {}
        }
        if self.reader.is_none() {
            self.reader = Some(Reader::open(&self.plugin)?);
        }
        let (symbols, strings) = self.reader.as_ref().unwrap().tables(data)?;
        let patched = if symbols == original.symbols && strings == original.strings {
            sections::mask_unreferenced(data, |section| self.roots.contains(section))?
        } else {
            sections::mask_owned(bitstream::with_symbol_tables(data, &symbols, &strings)?, |section| {
                self.roots.contains(section)
            })?
        };
        Ok(patched.map(Arc::from))
    }
}
fn bitcode(data: &[u8]) -> bool {
    data.starts_with(b"BC\xc0\xde") || data.starts_with(&[0xde, 0xc0, 0x17, 0x0b])
}
