use crate::{MapLayout, canonical_ifunc, contribution, extra_symbols, symbol_name, thunks};
use bald_elf_types::{STT_FILE, STT_SECTION, STT_TLS};
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId};
use bald_resolve_types::{Definition, Resolution};
use std::io::Write;

struct Contribution {
    position: usize,
    input: InputSectionId,
    offset: u64,
    size: u64,
}

impl Contribution {
    fn address(&self) -> (usize, u64) {
        (self.position, self.offset)
    }
}

/// One slot per placement, with zero for sections missing from the map.
struct RowIndex {
    starts: Vec<usize>,
    slots: Vec<usize>,
}

impl RowIndex {
    fn new(layout: MapLayout<'_, '_>) -> Self {
        let mut starts = Vec::with_capacity(layout.placements.len() + 1);
        starts.push(0);
        let mut total = 0;
        for file in layout.placements {
            total += file.len();
            starts.push(total);
        }
        Self { starts, slots: vec![0; total] }
    }

    fn set(&mut self, id: InputSectionId, row: usize) {
        self.slots[self.starts[id.file().index()] + id.section().index()] = row + 1;
    }

    fn get(&self, id: InputSectionId) -> Option<usize> {
        let file = id.file().index();
        let range = *self.starts.get(file)?..*self.starts.get(file + 1)?;
        self.slots[range].get(id.section().index())?.checked_sub(1)
    }
}

struct SymbolRow<'a> {
    row: usize,
    value: u64,
    size: u64,
    name: &'a [u8],
}

pub fn render(
    (par, mut parts): crate::Destination<'_>,
    out: &mut Vec<u8>,
    files: &[FileRef],
    resolution: &Resolution,
    layout: MapLayout<'_, '_>,
    demangle: bool,
) {
    let width = if files.first().is_some_and(|file| file.elf32) { 8 } else { 16 };
    let mut positions = vec![usize::MAX; layout.outsecs.len()];
    for (position, &section) in layout.order.iter().enumerate() {
        positions[section.index()] = position;
    }
    let gathered = crate::gather(par, (layout.placements.len(), crate::FILES), |file, gathered| {
        let (mut rows, mut folded) = (Vec::new(), Vec::new());
        for (section, placement) in layout.placements[file].iter().enumerate() {
            let input = InputSectionId::from_usize_unchecked(file, section);
            if let Some((output, offset, size)) = contribution(files, layout, input)
                && positions[output.index()] != usize::MAX
            {
                rows.push(Contribution { position: positions[output.index()], input, offset, size });
            } else if let Some(output) = placement.out_sec.output_section()
                && layout.full.is_some_and(|full| full.sections.icf_folded.contains(&input))
            {
                folded.push(((positions[output.index()], placement.offset), input));
            }
        }
        gathered.push((rows, folded));
    });
    let (rows, folded): (Vec<_>, Vec<_>) = gathered.into_iter().unzip();
    let (mut rows, mut folded) = match par {
        Some(par) => (bald_parallel_write::par_flatten(par, rows), bald_parallel_write::par_flatten(par, folded)),
        None => (rows.into_iter().flatten().collect(), folded.into_iter().flatten().collect()),
    };
    let order = |row: &Contribution| (row.position, row.offset, row.input);
    if let Some(par) = par.filter(|_| rows.len() >= 16384) {
        par.sort_unstable_by_key(&mut rows, order);
    } else {
        rows.sort_unstable_by_key(order);
    }
    let mut row_of = RowIndex::new(layout);
    for (index, row) in rows.iter().enumerate() {
        row_of.set(row.input, index);
    }
    assign_folds(&mut row_of, &rows, &mut folded);
    let mut symbols = symbols(par, files, resolution, layout, &row_of, &rows);
    drop(row_of);
    drop(folded);
    // Keep the original local-then-global order for equal-valued aliases.
    let key = |symbol: &SymbolRow<'_>| (symbol.row, symbol.value);
    if let Some(par) = par.filter(|_| symbols.len() >= 16384) {
        par.sort_by_key(&mut symbols, key);
    } else {
        symbols.sort_by_key(key);
    }
    let extras = extra_symbols::<true>(par, files, resolution, layout);
    let thunks = thunks(layout);
    if parts.is_none() || par.is_none() {
        out.reserve(128 * (rows.len() + symbols.len() + layout.order.len() + 1));
    }
    let _ = writeln!(out, "{:>width$} {:>width$} {:>8} {:>5} Out     In      Symbol", "VMA", "LMA", "Size", "Align");
    let mut row_index = 0;
    for (position, &section) in layout.order.iter().enumerate() {
        let output = &layout.outsecs[section];
        prefix(out, width, output.addr, output.lma.get(), output.size, output.align);
        out.extend_from_slice(&output.name);
        out.push(b'\n');
        if rows.get(row_index).is_none_or(|row| row.position != position)
            && !extras.iter().any(|extra| extra.output == section)
            && !thunks.iter().any(|(owner, _, _)| *owner == section)
        {
            prefix(out, width, output.addr, output.lma.get(), output.size, output.align);
            out.extend_from_slice(b"        <internal>:(");
            out.extend_from_slice(&output.name);
            out.extend_from_slice(b")\n");
        }
        let end = row_index + rows[row_index..].partition_point(|row| row.position == position);
        if end != row_index {
            crate::append_rows((par, parts.as_deref_mut()), out, &rows[row_index..end], |out, offset, chunk| {
                let first = row_index + offset;
                let mut symbol_index = symbols.partition_point(|symbol| symbol.row < first);
                for (row_index, row) in (first..).zip(chunk) {
                    let object = files[row.input.file().index()];
                    let section = row.input.section().index();
                    let header = &object.sections[section];
                    let size = row.size;
                    let address = output.addr + row.offset;
                    let load = output.lma.get() + row.offset;
                    prefix(out, width, address, load, size, header.sh_addralign.max(1));
                    out.extend_from_slice(b"        ");
                    out.extend_from_slice(&object.origin.source(object.name).display_bytes());
                    out.extend_from_slice(b":(");
                    out.extend_from_slice(object.section_name(header));
                    if layout.placements[row.input.file().index()][section].out_sec
                        == bald_layout_placement::EH_FRAME_SEC
                    {
                        let _ = write!(out, "+0x{:x}", row.offset);
                    }
                    out.extend_from_slice(b")\n");
                    while let Some(symbol) = symbols.get(symbol_index).filter(|symbol| symbol.row == row_index) {
                        prefix(
                            out,
                            width,
                            symbol.value,
                            load.wrapping_add(symbol.value.wrapping_sub(address)),
                            symbol.size,
                            1,
                        );
                        out.extend_from_slice(b"                ");
                        out.extend_from_slice(&symbol_name::<true>(symbol.name, demangle));
                        out.push(b'\n');
                        symbol_index += 1;
                    }
                }
            });
            row_index = end;
        }
        for &(_, address, size) in thunks.iter().filter(|(owner, _, _)| *owner == section) {
            prefix(out, width, address, output.lma.get() + address - output.addr, size, 4);
            out.extend_from_slice(b"        <internal>:(.text.thunk)\n");
        }
        for extra in extras.iter().filter(|extra| extra.output == section) {
            prefix(out, width, extra.value, extra.value, extra.size, extra.align);
            out.extend_from_slice(b"        ");
            if let Some(file) = extra.file {
                out.extend_from_slice(&files[file].origin.source(files[file].name).display_bytes());
                out.extend_from_slice(b":(COMMON)\n");
            } else {
                out.extend_from_slice(b"<internal>:(");
                out.extend_from_slice(&output.name);
                out.extend_from_slice(b")\n");
            }
            prefix(out, width, extra.value, extra.value, extra.size, 1);
            out.extend_from_slice(b"                ");
            out.extend_from_slice(&symbol_name::<true>(extra.name, demangle));
            out.push(b'\n');
        }
    }
    if let Some(script) = layout.script {
        for assign in script.symbol_assignments() {
            let Some(id) = resolution.lookup_idx(assign.name.as_bytes()) else { continue };
            let (global, value) = (&resolution.globals[id.index()], resolution.values.get(id).resolved_value());
            prefix(out, width, value, value, 0, 1);
            out.extend_from_slice(b"                ");
            out.extend_from_slice(&symbol_name::<true>(global.name(), demangle));
            out.push(b'\n');
        }
    }
}

// Folded globals belong under the last nonempty contribution with
// the same output section and offset. Walk the two lists backwards so
// even large groups of aliases need just one lookup.
fn assign_folds(index: &mut RowIndex, rows: &[Contribution], folded: &mut [((usize, u64), InputSectionId)]) {
    folded.sort_unstable_by_key(|&(key, _)| key);
    let mut candidates = rows.iter().enumerate().rev().filter(|(_, row)| row.size != 0).peekable();
    for &(key, input) in folded.iter().rev() {
        while candidates.next_if(|(_, row)| row.address() > key).is_some() {}
        if let Some(&(i, row)) = candidates.peek()
            && row.address() == key
        {
            index.set(input, i);
        }
    }
}

fn symbols<'a>(
    par: Option<&bald_par::Par>,
    files: &[FileRef<'a>],
    resolution: &Resolution<'a>,
    layout: MapLayout<'_, '_>,
    row_of: &RowIndex,
    contributions: &[Contribution],
) -> Vec<SymbolRow<'a>> {
    let locals = crate::gather(par, (files.len(), crate::FILES), |file, rows| {
        let object = files[file];
        for (index, symbol) in object.symbols[..object.first_global].iter().enumerate() {
            let name = object.sym_name(symbol);
            if name.is_empty() || matches!(symbol.sym_type(), STT_FILE | STT_SECTION) {
                continue;
            }
            let Some(section) = object.sym_real_section(index) else { continue };
            let id = InputSectionId::new(FileId::from_usize_unchecked(file), section);
            let Some(row) = row_of.get(id) else { continue };
            let owner = &contributions[row];
            if owner.input != id {
                // A folded section contributes globals only.
                continue;
            }
            let output = layout.order[owner.position];
            let offset = owner.offset;
            let value =
                layout.deletions.map_or(symbol.st_value, |deletions| deletions.remap(id, symbol.st_value.into()).get());
            let mut value = if layout.placements[file][section.index()].out_sec == bald_layout_placement::MERGE_SEC {
                let full = layout.full.expect("merged contribution");
                let map = &full.sections.merge[layout.placements[file][section.index()].merge_map().index()];
                layout.outsecs[output].addr + map.map_offset(symbol.st_value).unwrap_or(offset)
            } else if layout.placements[file][section.index()].out_sec == bald_layout_placement::EH_FRAME_SEC {
                let full = layout.full.expect("unwind contribution");
                full.synthetic
                    .eh
                    .label((full.synthetic.eh_sec, layout.outsecs), id, symbol.st_value)
                    .unwrap_or(layout.outsecs[output].addr + offset)
            } else {
                layout.outsecs[output].addr + offset + value
            };
            if symbol.sym_type() == STT_TLS {
                value = value.wrapping_sub(layout.full.and_then(|full| full.synthetic.tls).map_or(0, |tls| tls.vaddr));
            }
            rows.push(SymbolRow { row, value, size: symbol_size(layout, id, symbol.st_value, symbol.st_size), name });
        }
    });
    let globals = crate::gather(par, (resolution.globals.len(), crate::GLOBALS), |id, rows| {
        let global = &resolution.globals[id];
        let Definition::Section(origin) = global.def else { return };
        let assigned = resolution.values.get(GlobalId::from_usize_unchecked(id));
        if canonical_ifunc(files, layout, (global, assigned)) {
            return;
        }
        let object = files[origin.file.index()];
        let Some(section) = object.sym_real_section(origin.sym.index()) else { return };
        let id = InputSectionId::new(origin.file, section);
        let Some(row) = row_of.get(id) else { return };
        let symbol = &object.symbols[origin.sym.index()];
        rows.push(SymbolRow {
            row,
            value: if symbol.sym_type() == STT_TLS {
                assigned
                    .resolved_value()
                    .wrapping_sub(layout.full.and_then(|full| full.synthetic.tls).map_or(0, |tls| tls.vaddr))
            } else {
                assigned.resolved_value()
            },
            size: symbol_size(layout, id, symbol.st_value, symbol.st_size),
            name: global.name(),
        });
    });
    match par {
        Some(par) => bald_parallel_write::par_flatten(par, vec![locals, globals]),
        None => [locals, globals].into_iter().flatten().collect(),
    }
}

fn symbol_size(layout: MapLayout<'_, '_>, section: InputSectionId, start: u64, size: u64) -> u64 {
    if size == 0 {
        return 0;
    }
    // The same per-section view drives the final symbol table. Sections with
    // no instruction deletions, including ordinary debug inputs, stay unchanged.
    layout.deletions.map_or(size, |deletions| deletions.remap_size(section, start, size))
}

const SPACES: &[u8; 16] = b"                ";
const HEX: &[u8; 16] = b"0123456789abcdef";

#[inline]
fn hex(out: &mut Vec<u8>, mut value: u64, width: usize) {
    let mut digits = [0; 16];
    let mut start = digits.len();
    loop {
        start -= 1;
        digits[start] = HEX[(value & 15) as usize];
        value >>= 4;
        if value == 0 {
            break;
        }
    }
    out.extend_from_slice(&SPACES[..width.saturating_sub(digits.len() - start)]);
    out.extend_from_slice(&digits[start..]);
}

#[inline]
fn decimal(out: &mut Vec<u8>, mut value: u64) {
    if value < 10 {
        out.extend_from_slice(&SPACES[..4]);
        out.push(b'0' + value as u8);
        return;
    }
    let mut digits = [0; 20];
    let mut start = digits.len();
    loop {
        start -= 1;
        digits[start] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    out.extend_from_slice(&SPACES[..5usize.saturating_sub(digits.len() - start)]);
    out.extend_from_slice(&digits[start..]);
}

#[inline]
fn prefix(out: &mut Vec<u8>, width: usize, value: u64, load: u64, size: u64, align: u64) {
    hex(out, value, width);
    out.push(b' ');
    hex(out, load, width);
    out.push(b' ');
    hex(out, size, 8);
    out.push(b' ');
    decimal(out, align);
    out.push(b' ');
}

#[cfg(test)]
mod tests {
    use super::{Contribution, RowIndex, assign_folds, prefix};
    use bald_input_types::InputSectionId;

    #[test]
    fn folds_use_the_last_nonempty_contribution_in_the_same_output() {
        let id = InputSectionId::from_u32;
        let mut index = RowIndex { starts: vec![0, 4, 9], slots: vec![0; 9] };
        let rows = [
            Contribution { position: 0, offset: 7, input: id(0, 0), size: 2 },
            Contribution { position: 0, offset: 7, input: id(0, 1), size: 1 },
            Contribution { position: 0, offset: 7, input: id(0, 2), size: 0 },
            Contribution { position: 1, offset: 7, input: id(0, 3), size: 4 },
        ];
        let mut aliases =
            [((1, 7), id(1, 0)), ((0, 8), id(1, 1)), ((0, 7), id(1, 2)), ((0, 6), id(1, 3)), ((0, 7), id(1, 4))];
        assign_folds(&mut index, &rows, &mut aliases);
        assert_eq!(
            (0..5).map(|section| index.get(id(1, section))).collect::<Vec<_>>(),
            [Some(3), None, Some(1), None, Some(1)]
        );
        assert_eq!(index.get(id(0, 4)), None);
        assert_eq!(index.get(id(2, 0)), None);
    }

    #[test]
    fn map_numeric_columns_match_standard_formatting_at_width_boundaries() {
        let values = [0, 1, 9, 10, 15, 16, u32::MAX as u64, 1u64 << 32, u64::MAX];
        for width in [8, 16] {
            for value in values {
                for size in values {
                    for align in [0, 1, 4, 16, 256, u64::MAX] {
                        let load = value.wrapping_add(1);
                        let mut actual = Vec::new();
                        prefix(&mut actual, width, value, load, size, align);
                        let expected = format!("{value:>width$x} {load:>width$x} {size:>8x} {align:>5} ");
                        assert_eq!(actual, expected.as_bytes());
                    }
                }
            }
        }
    }
}
