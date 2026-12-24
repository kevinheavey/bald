//! The import directory that GNU import libraries bring as input sections.

use anyhow::{Context, Result, bail};
use bald_arithmetic::align_up_pow2 as align_up;
use bald_coff::CoffObject;
use bald_pe_placements::Placements;
use bald_pe_write_plan::{OutSec, TraditionalImportPlan};
use bald_pe_write_types::OutputSectionId;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// GNU/MinGW import libraries encode the import directory as ordinary grouped
/// COFF contributions. The `$2` descriptors must be followed by a null
/// descriptor before the `$4` lookup table. GNU dlltool leaves that terminator
/// for the linker to synthesize, so reserve a zero-filled slot and shift every
/// later contribution. Also retain the descriptor and IAT ranges for the PE
/// data directories.
pub fn plan(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    out_index: &FxHashMap<&[u8], OutputSectionId>,
    outsecs: &mut [OutSec],
    placements: &mut [Placements],
    gnu_word: Option<u64>,
) -> Result<Option<TraditionalImportPlan>> {
    let Some(&idata_out) = out_index.get(b".idata".as_slice()) else {
        return Ok(None);
    };
    // The few objects with a section there; the passes below read only these.
    let importers: Vec<usize> = (par.iter(&*placements).enumerate())
        .filter(|(_, places)| places.kept().any(|(_, place)| place.out == idata_out))
        .map(|(oi, _)| oi)
        .collect();
    let mut dir_start: Option<u64> = None;
    let mut descriptors_end = 0u64;
    let mut null_start: Option<u64> = None;
    let mut null_end = 0u64;
    for &oi in &importers {
        let object = &objects[oi];
        for (si, section) in object.sections.iter().enumerate() {
            let placement = placements[oi][si];
            if placement.dropped() || placement.out != idata_out {
                continue;
            }
            let name = object.section_name_at(si);
            let size = section.size_of_raw_data as u64;
            if name == b".idata$2" && size > 0 {
                // Not whole descriptors, so not an import directory: like
                // lld-link and link.exe, place the bytes as ordinary data.
                if !size.is_multiple_of(20) {
                    return Ok(None);
                }
                dir_start = Some(dir_start.map_or(placement.off, |start| start.min(placement.off)));
                descriptors_end = descriptors_end.max(placement.off + size);
            } else if name == b".idata$3" && size > 0 {
                if object.section_data(section).iter().any(|&byte| byte != 0) {
                    bail!("{}: traditional import terminator section is not zero-filled", object.name);
                }
                null_start = Some(null_start.map_or(placement.off, |start| start.min(placement.off)));
                null_end = null_end.max(placement.off + size);
            }
        }
    }
    let Some(dir_start) = dir_start else {
        return Ok(None);
    };
    match null_start {
        None => {
            // Shift by an aligned amount, rather than aligning the end of
            // the new descriptor: every following chunk was already aligned.
            // Only twenty of these bytes belong to the import directory.
            let align = outsecs[idata_out.index()].align;
            // GNU's script aligns the lookup table once, after its LONG(0)s:
            // the move is from the word boundary already taken to that one.
            let inserted = match gnu_word {
                Some(word) => {
                    let moved = align_up(descriptors_end + 20, word) - align_up(descriptors_end, word);
                    if moved.is_multiple_of(align) { moved } else { align_up(moved, align) }
                }
                None => align_up(20, align),
            };
            for &oi in &importers {
                let object = &objects[oi];
                for (si, _) in object.sections.iter().enumerate() {
                    let placement = &mut placements[oi][si];
                    if !placement.dropped()
                        && placement.out == idata_out
                        && placement.off >= descriptors_end
                        && object.section_name_at(si) != b".idata$2"
                    {
                        placement.off =
                            placement.off.checked_add(inserted).context("traditional import layout exceeds 64 bits")?;
                    }
                }
            }
            let idata = &mut outsecs[idata_out.index()];
            idata.size = idata.size.checked_add(inserted).context("traditional import layout exceeds 64 bits")?;
        }
        Some(start) if start < descriptors_end || null_end - start < 20 => {
            bail!("traditional import table has an invalid null-descriptor contribution");
        }
        Some(_) => {}
    }

    let mut iat_start: Option<u64> = None;
    let mut iat_end = 0u64;
    for &oi in &importers {
        let object = &objects[oi];
        for (si, section) in object.sections.iter().enumerate() {
            let placement = placements[oi][si];
            let size = section.size_of_raw_data as u64;
            if !placement.dropped()
                && placement.out == idata_out
                && object.section_name_at(si) == b".idata$5"
                && size > 0
            {
                iat_start = Some(iat_start.map_or(placement.off, |start| start.min(placement.off)));
                iat_end = iat_end.max(placement.off + size);
            }
        }
    }
    let iat_start = iat_start.context("traditional import table has descriptors but no IAT contributions")?;
    Ok(Some(TraditionalImportPlan {
        out: idata_out,
        dir_off: dir_start,
        // Only the first null descriptor terminates this directory. An
        // oversized `$3` contribution may contain more zeros, but those bytes
        // are not part of the advertised table.
        dir_size: descriptors_end + 20 - dir_start,
        iat_off: iat_start,
        iat_size: iat_end - iat_start,
    }))
}
