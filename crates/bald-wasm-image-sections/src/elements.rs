//! The section with the segments that fill tables.
use anyhow::{Context, Result};
use bald_wasm_binary::binary::{Pointer, section, uint};
use bald_wasm_index_sections as sections;
use bald_wasm_object::object::Import;
use bald_wasm_patch::Patcher;

pub(crate) struct Elements<'c> {
    /// Segments of the inputs that code copies from.
    pub passive: &'c [(usize, usize, &'c bald_wasm_const_expr::Element)],
    /// The functions whose addresses are taken.
    pub functions: &'c [u64],
    /// The table that they go into.
    pub table: Option<u32>,
    pub memory64: bool,
    pub table64: bool,
}

/// Whether code refers to functions that no table has to have.
fn declares_functions(patcher: &Patcher<'_, '_>) -> bool {
    let active = patcher.inputs.active();
    patcher.inputs.objects().iter().enumerate().any(|(i, object)| active[i] && object.declares_functions())
}

/// Write a segment of object `oi`.
fn write_passive(
    oi: usize,
    element: &bald_wasm_const_expr::Element,
    patcher: &Patcher<'_, '_>,
    p: &mut Vec<u8>,
) -> Result<()> {
    element.write(p, &patcher.inputs.rows()[oi], |si| {
        let function = patcher.function_value(patcher.resolve((oi, si as usize)));
        Ok(u32::try_from(function.context("passive element references a discarded symbol")?)?)
    })
}

impl Elements<'_> {
    /// Where the functions start in the table, as an expression.
    fn offset(&self, imports: &[Import<'_>], patcher: &Patcher<'_, '_>) -> Result<Vec<u8>> {
        let mut offset = Vec::new();
        if patcher.opts.pic() {
            let table_base32 = imports.iter().position(|i| i.name == "__table_base32");
            sections::global_value(
                &mut offset,
                if self.memory64 && !self.table64 {
                    table_base32.context("wasm64 table32 PIC element segment requires __table_base32")? as u32
                } else {
                    imports
                        .iter()
                        .position(|i| i.module == "env" && i.name == "__table_base")
                        .context("PIC element segment requires __table_base")? as u32
                },
            );
        } else {
            Pointer::checked(patcher.opts.module.table_base, self.table64)?.expression(&mut offset);
        }
        Ok(offset)
    }

    fn write_active(&self, imports: &[Import<'_>], patcher: &Patcher<'_, '_>, p: &mut Vec<u8>) -> Result<()> {
        let table = self.table.unwrap();
        let offset = self.offset(imports, patcher)?;
        let functions = self.functions.iter().map(|&f| u32::try_from(f)).collect::<Result<Vec<_>, _>>()?;
        sections::table_functions(p, table, &offset, functions.len() as u32, functions.into_iter());
        Ok(())
    }

    /// How many segments there are, with one that declares functions.
    fn count(&self, declares: bool) -> u32 {
        self.passive.len() as u32 + u32::from(!self.functions.is_empty()) + u32::from(declares)
    }

    fn write_passives(&self, patcher: &Patcher<'_, '_>, p: &mut Vec<u8>) -> Result<()> {
        for &(oi, _, element) in self.passive {
            write_passive(oi, element, patcher, p)?;
        }
        Ok(())
    }

    /// `declared` counts all functions.
    pub(crate) fn write(
        &self,
        imports: &[Import<'_>],
        declared: u32,
        patcher: &Patcher<'_, '_>,
        output: &mut Vec<u8>,
        p: &mut Vec<u8>,
    ) -> Result<()> {
        let declares = declares_functions(patcher);
        let count = self.count(declares);
        if count == 0 {
            return Ok(());
        }
        p.clear();
        uint(p, count);
        self.write_passives(patcher, p)?;
        if !self.functions.is_empty() {
            self.write_active(imports, patcher, p)?;
        }
        if declares {
            sections::declared_functions(p, declared);
        }
        section(output, 9, p);
        Ok(())
    }
}
