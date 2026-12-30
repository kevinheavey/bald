use anyhow::{Context, Result, ensure};
use bald_wasm_instructions::{Kind, Operand};
use bald_wasm_object::object::relocations::Relocs;
use bald_wasm_object::object::{Chunk, Object, Reloc};
use hashbrown::HashMap;

/// For each function, where its code uses data and element segments by number.
type Uses = Vec<Vec<(usize, usize)>>;

/// The uses of data segments and those of element segments.
pub fn code_references(object: &Object<'_>) -> Result<(Uses, Uses)> {
    let mut code_data_refs = Vec::new();
    let mut code_element_refs = Vec::new();
    for chunk in &object.code {
        let mut data_refs = Vec::new();
        let mut element_refs = Vec::new();
        let rows = object.relocs(chunk);
        // Ordinary direct calls need no operand lookup. Defer the per-body
        // map until the scanner reports an operand that queries it.
        let relocs = std::cell::OnceCell::new();
        bald_wasm_instructions::scan(chunk.bytes, |operand| {
            let Operand { kind, start, end, index } = operand;
            let relocs = relocs.get_or_init(|| rows.iter().map(|r| (r.offset, r)).collect::<HashMap<_, _>>());
            match kind {
                Kind::TableUse => {}
                Kind::Type => {
                    ensure!((index as usize) < object.type_info.len(), "invalid code type index {index}");
                    let reloc = relocs.get(&start).context(
                        "GC/typed-reference code type index requires a padded R_WASM_TYPE_INDEX_LEB relocation",
                    )?;
                    ensure!(
                        reloc.type_index() == Some(bald_wasm_object::object::TypeIndex(index)) && end - start == 5,
                        "code type index and relocation disagree"
                    );
                }
                Kind::Function | Kind::Table => {
                    let table = kind == Kind::Table;
                    let reloc = relocs.get(&start).context(if table {
                        "table.init requires a padded table-number relocation"
                    } else {
                        "ref.func requires a function-index relocation"
                    })?;
                    ensure!(
                        reloc.kind == if table { 20 } else { 0 }
                            && object.symbols[reloc.index()].index == index
                            && (!table || end - start == 5),
                        "{} and relocation disagree",
                        if table { "table.init table index" } else { "ref.func" }
                    );
                }
                Kind::Data => check_segment_index::<false>(object, chunk, relocs, operand, &mut data_refs)?,
                Kind::Element => check_segment_index::<true>(object, chunk, relocs, operand, &mut element_refs)?,
            }
            Ok(())
        })?;
        code_data_refs.push(data_refs);
        code_element_refs.push(element_refs);
    }
    Ok((code_data_refs, code_element_refs))
}

fn check_segment_index<const ELEMENT: bool>(
    object: &Object<'_>,
    chunk: &Chunk<'_>,
    relocs: &HashMap<usize, Reloc>,
    operand: Operand,
    refs: &mut Vec<(usize, usize)>,
) -> Result<()> {
    let kind = const { if ELEMENT { "element" } else { "data" } };
    let start = operand.start;
    let index = operand.index as usize;
    ensure!(
        index < if ELEMENT { object.elements.len() } else { object.data.len() },
        "invalid runtime {kind} segment index"
    );
    ensure!(
        if ELEMENT { object.elements[index].is_some() } else { object.runtime_data(index) },
        "runtime {kind} indices require passive {kind} segments"
    );
    let end = operand.end;
    ensure!(!overlaps(object.relocs(chunk), relocs, start, end), "runtime {kind} index overlaps a relocation");
    refs.push((start, index));
    Ok(())
}

#[inline]
fn overlaps(rows: Relocs<'_>, indexed: &HashMap<usize, Reloc>, start: usize, end: usize) -> bool {
    // Small tables keep their linear scan. Duplicate starts are rejected by
    // parsing, but preserve the scan's behavior for synthesized objects too.
    if !use_index(rows.iter().len(), indexed.len()) {
        return rows.iter().any(|r| r.offset < end && start < r.offset + r.width());
    }
    indexed_overlap(start, end, |offset| indexed.get(&offset).map(|r| r.width()))
}
#[inline(always)]
fn use_index(rows: usize, keys: usize) -> bool {
    rows > 128 && keys == rows
}
#[inline(always)]
fn indexed_overlap(start: usize, end: usize, width: impl Fn(usize) -> Option<usize>) -> bool {
    // Relocation fields are at most ten bytes wide. Reuse the map already
    // built for type/function operands, probing only starts that can overlap.
    // A segment-index operand is at most five bytes, so at most 14 probes.
    (start.saturating_sub(9)..end).any(|offset| width(offset).is_some_and(|n| start < offset + n))
}

#[cfg(test)]
mod tests;
