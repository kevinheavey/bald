mod reuse;

use anyhow::{Context, Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_compress::compress::Location;
use bald_wasm_const_expr::global::GlobalRef;
use bald_wasm_object::object::{Chunk, Custom, Object, Reloc};
use bald_wasm_partial_types::Resolution;
use bald_wasm_patch::Tombstone;
use bald_wasm_values::values::IndexedValues;
use hashbrown::HashMap;

/// Code, globals and data never reach a discarded symbol.
const ADDEND: Tombstone = Tombstone::Addend;

pub struct Patcher<'view, 'a> {
    pub replan: Option<&'view bald_relink_reuse::Session>,
    pub inputs: bald_wasm_object::numbering::PartialInputs<'view, 'a>,
    pub resolution: &'view Resolution<'a>,
    pub symbol_ids: &'view IndexedValues<u32>,
    pub got: &'view HashMap<Ref, u32>,
    pub values: &'view IndexedValues<u32>,
    pub table_slots: &'view bald_wasm_partial_types::table::FunctionSlots,
    pub code_starts: &'view HashMap<Ref, u64>,
    pub code_locations: &'view HashMap<Ref, Location>,
    /// Each live input data segment's address in the output memory, and
    /// its offset within its output segment.
    pub segment_addresses: &'view IndexedValues<u64>,
    pub segment_offsets: &'view IndexedValues<usize>,
    pub section_offsets: &'view HashMap<Ref, u64>,
}
/// A live object from this patcher's selection, including all contributions
/// to be grouped using its COMDAT metadata.
pub struct CustomObject<'p, 'view, 'a> {
    patcher: &'p Patcher<'view, 'a>,
    owner: usize,
    object: &'view Object<'a>,
}

impl<'p, 'view, 'a> CustomObject<'p, 'view, 'a> {
    #[inline]
    pub fn source(&self) -> (usize, &'view Object<'a>) {
        (self.owner, self.object)
    }

    #[inline]
    pub fn sections(self) -> impl Iterator<Item = CustomSection<'p, 'view, 'a>> {
        self.object.custom.iter().map(move |section| CustomSection {
            patcher: self.patcher,
            owner: self.owner,
            section,
        })
    }
}

pub struct CustomSection<'p, 'view, 'a> {
    patcher: &'p Patcher<'view, 'a>,
    owner: usize,
    section: &'view Custom<'a>,
}

impl<'view, 'a> CustomSection<'_, 'view, 'a> {
    #[inline]
    pub fn section(&self) -> &'view Custom<'a> {
        self.section
    }

    #[inline]
    pub fn patch(self) -> Result<(Vec<u8>, Vec<Reloc>)> {
        // A discarded target takes the section's tombstone, as in a final link.
        let tombstone = bald_wasm_patch::tombstone(&self.section.name);
        self.patcher.patch::<true>(self.owner, &self.section.chunk, None, 0, tombstone)
    }
}

impl<'view, 'a> Patcher<'view, 'a> {
    /// Select the chunk and its relocation table from one object.
    ///
    /// ```compile_fail,E0624
    /// use bald_wasm_partial_patch::Patcher;
    /// fn mismatch(p: &Patcher<'_, '_>) {
    ///     let _ = p.patch::<false>(0, &p.inputs.objects()[1].code[0], None, 0, ADDEND);
    /// }
    /// ```
    #[inline]
    pub fn code(&self, owner: usize, index: usize) -> Result<(Vec<u8>, Vec<Reloc>)> {
        self.patch::<false>(owner, &self.inputs.objects()[owner].code[index], None, 0, ADDEND)
    }

    #[inline]
    pub fn global(&self, owner: usize, index: usize) -> Result<(Vec<u8>, Vec<Reloc>)> {
        self.patch::<false>(owner, &self.inputs.objects()[owner].defined_globals[index], Some(index), 0, ADDEND)
    }

    #[inline]
    pub fn data(&self, owner: usize, index: usize, place: u64) -> Result<(Vec<u8>, Vec<Reloc>)> {
        self.patch::<false>(owner, &self.inputs.objects()[owner].data[index], None, place, ADDEND)
    }

    #[inline]
    pub fn custom_objects(&self) -> impl Iterator<Item = CustomObject<'_, 'view, 'a>> {
        self.inputs.live().iter().map(move |&(owner, object)| CustomObject { patcher: self, owner, object })
    }

    fn patch<const DEBUG: bool>(
        &self,
        oi: usize,
        chunk: &Chunk<'_>,
        global: Option<usize>,
        place: u64,
        tombstone: Tombstone,
    ) -> Result<(Vec<u8>, Vec<Reloc>)> {
        let Self { inputs, resolution, symbol_ids, got, values, code_locations, .. } = *self;
        let objects = inputs.objects();
        let type_maps = inputs.rows();
        let resolve = |r| resolution.resolve(objects, r);
        let mut edits: Vec<(Reloc, usize)> = objects[oi]
            .relocs(chunk)
            .iter()
            .map(|r| {
                let width = r.width();
                (r, width)
            })
            .collect();
        if let Some(gi) = global {
            let references = &objects[oi].global_refs[gi];
            if references.len() >= 32
                && references.is_sorted_by_key(|r| r.start)
                && edits.is_sorted_by_key(|(r, _)| r.offset)
            {
                ordered_global_edits(&objects[oi], gi, &mut edits)?;
            } else {
                for reference in references {
                    if edits.iter().any(|(r, _)| r.offset == reference.start) {
                        continue;
                    }
                    edits.push(global_edit(&objects[oi], reference)?);
                }
            }
        }
        edits.sort_by_key(|(r, _)| r.offset);
        let key = self.replan.map(|_| self.reuse_key(oi, chunk, DEBUG, place, &edits));
        if let Some((session, key)) = self.replan.zip(key)
            && let Some(payload) = session.probe(key)
            && let Some(result) = reuse::decode(&payload)
        {
            session.accept(key, payload, !edits.is_empty());
            return Ok(result);
        }
        let mut bytes = vec![];
        let mut relocs = vec![];
        let mut previous = 0;
        for (mut rel, old_width) in edits {
            bytes.extend_from_slice(&chunk.bytes[previous..rel.offset]);
            let old_offset = rel.offset;
            rel.offset = bytes.len();
            // A type index (R_WASM_TYPE_INDEX_LEB) has no symbol to resolve.
            let r = rel.symbol_index().map(|index| resolve((oi, index.0 as usize)));
            if r.is_some_and(|target| !symbol_ids.contains_key(&target)) {
                ensure!(DEBUG, "live relocation targets a discarded symbol");
                let start = bytes.len();
                bytes.resize(start + rel.width(), 0);
                let value = tombstone.value(rel.addend as u64);
                rel.write_value(&mut bytes[start..], if rel.width() <= 5 { value & 0xffff_ffff } else { value })?;
                previous = old_offset + old_width;
                continue;
            }
            let value = match r {
                None => Some(u64::from(type_maps[oi][rel.index()])),
                Some(target) => match rel.kind {
                    9 => {
                        let section = objects[target.0].symbols[target.1].index as usize;
                        rel.addend +=
                            *self.section_offsets.get(&(target.0, section)).context("missing partial section offset")?
                                as i64;
                        Some(u64::from(rel.addend as u32))
                    }
                    8 | 22 => {
                        let object = &objects[target.0];
                        let symbol = &object.symbols[target.1];
                        let value = if symbol.undefined() {
                            0
                        } else {
                            let code = (target.0, symbol.index as usize - object.imports.len());
                            let location = code_locations.get(&code).context("missing partial function location")?;
                            self.code_starts.get(&code).copied().unwrap_or(0).wrapping_add_signed(if rel.addend < 0 {
                                rel.addend
                            } else {
                                location.address(rel.addend)? as i64
                            })
                        };
                        Some(if rel.kind == 8 { value & u64::from(u32::MAX) } else { value })
                    }
                    1 | 2 | 12 | 18 | 19 | 24 => {
                        let function = values.get(&target).context("missing function relocation value")?;
                        Some(
                            self.table_slots
                                .relocation(u64::from(*function), rel.kind)
                                .context("missing function table index")?
                                .wrapping_add_signed(rel.addend),
                        )
                    }
                    7 | 13 => Some(u64::from(
                        *got.get(&target).or_else(|| values.get(&target)).context("missing global relocation value")?,
                    )),
                    0 | 10 | 20 | 26 => {
                        Some(u64::from(*values.get(&target).context("missing index relocation value")?))
                    }
                    3 | 4 | 5 | 11 | 14 | 15 | 16 | 17 | 21 | 23 | 25 | 27 => {
                        Some(self.address(target, &rel, place + old_offset as u64)?)
                    }
                    _ => None,
                },
            };
            if let Some(value) = value {
                let start = bytes.len();
                bytes.resize(start + rel.width(), 0);
                rel.write_value(&mut bytes[start..], value)?;
            } else {
                bytes.extend_from_slice(&chunk.bytes[old_offset..old_offset + old_width]);
            }
            previous = old_offset + old_width;
            if let Some(r) = r {
                if matches!(rel.kind, 8 | 22) {
                    let object = &objects[r.0];
                    if let Some(ci) = object.symbols[r.1].index.checked_sub(object.imports.len() as u32)
                        && let Some(location) = code_locations.get(&(r.0, ci as usize))
                    {
                        // Keep the addend relative to the relocated function.
                        // Negative addends precede the function and do not move.
                        if rel.addend >= 0 {
                            rel.addend = location.address(rel.addend)?.try_into()?;
                        }
                    }
                }
                rel.index = symbol_ids[&r];
            } else {
                rel.index = type_maps[oi][rel.index()];
            }
            relocs.push(rel);
        }
        bytes.extend_from_slice(&chunk.bytes[previous..]);
        if let Some((session, key)) = self.replan.zip(key) {
            session.record(key, &reuse::encode(&bytes, &relocs));
        }
        Ok((bytes, relocs))
    }

    /// The memory address that wasm-ld writes in -r output, where the data
    /// segments have addresses too: a defined symbol's address plus the
    /// addend (TLS relocations take the offset within the TLS segment, and
    /// R_WASM_MEMORY_ADDR_LOCREL_I32/I64 the distance from `place`), and zero
    /// for an undefined or common symbol. Relinking recomputes these values;
    /// tools that read the object, like llvm-nm and llvm-dwarfdump, show them.
    fn address(&self, target: Ref, rel: &Reloc, place: u64) -> Result<u64> {
        let symbol = &self.inputs.objects()[target.0].symbols[target.1];
        let segment = (target.0, symbol.index as usize);
        let value = if symbol.undefined() || symbol.common() {
            // A common symbol stays one, with no address until a final link.
            return Ok(0);
        } else if symbol.absolute() {
            symbol.offset
        } else if matches!(rel.kind, 21 | 25) {
            *self.segment_offsets.get(&segment).context("TLS relocation against a discarded segment")? as u64
                + symbol.offset
        } else {
            *self.segment_addresses.get(&segment).context("memory relocation against a discarded segment")?
                + symbol.offset
        };
        let mut value = value.wrapping_add_signed(rel.addend);
        if matches!(rel.kind, 23 | 27) {
            value = value.wrapping_sub(place);
        }
        Ok(if rel.width() <= 5 { value & u64::from(u32::MAX) } else { value })
    }
}

#[cfg(test)]
mod tests;

/// Type indices are encoded directly. Other initializer operands refer to
/// the symbol table via function or global index relocations.
#[inline]
fn global_edit(object: &Object<'_>, reference: &GlobalRef) -> Result<(Reloc, usize)> {
    let (kind, index) = match reference.kind {
        6 => (6, reference.index),
        kind => (if kind == 0 { 0 } else { 7 }, object.initializer_symbol(reference)?.try_into()?),
    };
    let reloc = Reloc { kind, offset: reference.start, index, addend: 0 };
    Ok((reloc, reference.end - reference.start))
}

// Sorted references can only repeat the previous reference's start. Search the
// immutable original edit prefix once; appended synthetic edits need no search.
#[inline(never)]
fn ordered_global_edits(object: &Object<'_>, global: usize, edits: &mut Vec<(Reloc, usize)>) -> Result<()> {
    let original = edits.len();
    let mut cursor = 0;
    let mut previous = None;
    for reference in &object.global_refs[global] {
        if previous == Some(reference.start) {
            continue;
        }
        previous = Some(reference.start);
        while cursor < original && edits[cursor].0.offset < reference.start {
            cursor += 1;
        }
        if cursor < original && edits[cursor].0.offset == reference.start {
            continue;
        }
        edits.push(global_edit(object, reference)?);
    }
    Ok(())
}

#[cfg(test)]
mod global_edits_tests;
