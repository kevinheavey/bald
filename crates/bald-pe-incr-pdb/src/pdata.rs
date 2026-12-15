//! A re-placed object's `.pdata` contributions. Its records join the sorted
//! exception table, so each `.pdata` section's contribution starts at its
//! first record's place there, with the section's size, as a fresh link
//! records the section where it placed it.
use bald_coff::CoffObject;
use bald_pdb_model::Contribution;
use bald_pe_incr_image::image::Image;
use bald_pe_incr_place::place::Layout;
use bald_pe_incr_state::state::State;
use bald_pe_incr_tables::headers::{DIRECTORY_EXCEPTION, Headers};

pub fn contributions(
    state: &State,
    image: &Image<'_>,
    object: &CoffObject<'_>,
    layout: &Layout,
    numbers: &[u16],
    module: u16,
) -> Vec<Contribution> {
    let Some((out, used)) = state.pdata else {
        return Vec::new();
    };
    let o = &state.outputs[out as usize];
    let (Some(table), Some(&section)) = (image.read(o.file_off as usize, used as usize), numbers.get(out as usize))
    else {
        return Vec::new();
    };
    let record = state.pdata_record().width();
    let begins: Vec<u32> = table.chunks_exact(record).map(begin).collect();
    let mut out = Vec::new();
    for &si in &layout.pdata {
        let header = &object.sections[si];
        // The first record's function: what its BeginAddress relocates to.
        let first = object.relocs(si).find(|r| r.virtual_address == 0).and_then(|r| {
            let rva = *layout.actual.get(r.symbol.index())?;
            let addend = object.section_data(header).get(..4)?;
            let addend = u32::from_le_bytes(addend.try_into().ok()?);
            u32::try_from(rva).ok()?.checked_add(addend)
        });
        let Some(at) = first.and_then(|begin| begins.binary_search(&begin).ok()) else {
            continue;
        };
        if section == 0 || header.size_of_raw_data == 0 {
            continue;
        }
        out.push(Contribution {
            module,
            section,
            offset: (at * record) as u32,
            size: header.size_of_raw_data,
            characteristics: header.characteristics,
            data_crc: bald_pdb_model::data_crc(object.data, header.pointer_to_raw_data, header.size_of_raw_data),
        });
    }
    out
}

fn begin(record: &[u8]) -> u32 {
    u32::from_le_bytes([record[0], record[1], record[2], record[3]])
}

/// Where the records of the objects a patch kept sit in the re-sorted
/// exception table, when records before them came, went or moved: the table's
/// section number and (old offset, new offset) for each record that moved,
/// by old offset. Kept objects' functions keep their addresses, so each
/// record is found again by its BeginAddress.
pub fn moved(
    par: &bald_par::Par,
    state: &State,
    headers: &Headers,
    image: &Image<'_>,
    numbers: &[u16],
) -> Option<(u16, Vec<(u32, u32)>)> {
    let (out, used) = state.pdata?;
    let section = *numbers.get(out as usize)?;
    let o = &state.outputs[out as usize];
    let at = headers.directory_at(DIRECTORY_EXCEPTION);
    let directory = image.base().get(at..at + 8)?;
    let (rva, old_used) = (begin(directory), begin(&directory[4..]));
    if section == 0 || u64::from(rva) != o.rva {
        return None;
    }
    let start = o.file_off as usize;
    let old = image.base().get(start..start + old_used as usize)?;
    let new = image.read(start, used as usize)?;
    let record = state.pdata_record().width();
    use rayon::prelude::*;
    let begins: Vec<u32> = par.chunks_exact(&new, record).map(begin).collect();
    // Both tables are sorted, so each part of the old one finds its first
    // record by bisection and the rest by walking on; a record out of order
    // is found by bisection again.
    const PART: usize = 1 << 12;
    let parts: Vec<Vec<(u32, u32)>> = par
        .chunks(old, PART * record)
        .enumerate()
        .map(|(p, part)| {
            let (mut j, mut last) = (0, None);
            let mut moved = Vec::new();
            for (k, r) in part.chunks_exact(record).enumerate() {
                let b = begin(r);
                if last.is_none_or(|last| b < last) {
                    j = begins.partition_point(|&x| x < b);
                } else {
                    j += begins[j..].iter().take_while(|&&x| x < b).count();
                }
                last = Some(b);
                let i = p * PART + k;
                if begins.get(j) == Some(&b) && i != j {
                    moved.push(((i * record) as u32, (j * record) as u32));
                }
            }
            moved
        })
        .collect();
    let moved = parts.concat();
    (!moved.is_empty()).then_some((section, moved))
}

/// `moved`'s, and the unchanged owners' CRT table entries a reflow moved
/// (`bald_pe_incr_ordered::moved`), by section.
pub fn moved_all(
    par: &bald_par::Par,
    state: &State,
    headers: &Headers,
    image: &Image<'_>,
    numbers: &[u16],
) -> Vec<(u16, Vec<(u32, u32)>)> {
    let mut sections: Vec<(u16, Vec<(u32, u32)>)> = moved(par, state, headers, image, numbers).into_iter().collect();
    for m in state.ordered.as_ref().map_or(&[][..], |g| g.moves.as_slice()).iter().filter(|m| m.changed()) {
        let (Some(&section), Ok(old), Ok(new)) =
            (numbers.get(m.output as usize), u32::try_from(m.old.0), u32::try_from(m.new.0))
        else {
            continue;
        };
        match sections.iter_mut().find(|s| s.0 == section) {
            Some((_, list)) => list.push((old, new)),
            None => sections.push((section, vec![(old, new)])),
        }
    }
    for (_, list) in &mut sections {
        list.sort_unstable();
    }
    sections
}
