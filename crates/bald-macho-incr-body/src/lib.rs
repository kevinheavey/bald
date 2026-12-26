//! Retarget synthetic consumers when a public name follows its physical body.
#![forbid(unsafe_code)]
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_core::{Arch64, Def};
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_place::place::Mini;
use bald_macho_incr_state::StateView;
use bald_macho_incr_tables::relocate::{Fixup, Relocated};
use rustc_hash::{FxHashMap, FxHashSet};

/// Return old synthetic fixup locations that the new fixups replace. Source
/// consumers have already joined the patch's dependency closure.
pub fn repair(
    mini: &Mini,
    state: &StateView<'_>,
    image: &OutputImage,
    relocated: &mut Relocated,
    entry: Option<&str>,
    init: Option<&str>,
) -> Result<Vec<(u64, u64)>, String> {
    repair_headers(mini, image, relocated)?;
    let mut moved = FxHashMap::default();
    let thunked: FxHashSet<_> = mini.thunks.iter().map(|thunk| thunk.name).collect();
    for (&name, &def) in &mini.globals {
        if !matches!(def, Def::Section { .. }) || thunked.contains(&name) {
            continue;
        }
        let Some(old) = mini.recorded.get(name.index()).copied().flatten().map(|index| state.global_at(index as usize))
        else {
            continue;
        };
        let address = bald_macho_reloc_target::final_addr(&mini.out_secs, &mini.placements, &mini.objects, def);
        if old.addr != 0 && old.addr != address {
            moved.insert(old.name, (old.addr, address));
        }
    }
    let mut replaced = Vec::new();
    if moved.is_empty() {
        return Ok(replaced);
    }
    for (name, slot) in state.local_got() {
        let Some(&(_, target)) = moved.get(name) else {
            continue;
        };
        let at = image.file_offset(slot).ok_or("a retained GOT slot is outside the image")?;
        relocated.writes.push((at, target.to_le_bytes().to_vec()));
        relocated.fixups.push((
            slot,
            Fixup::Rebase {
                target: target.checked_sub(image.base()).ok_or("a moved GOT target precedes the image")?,
                auth: None,
            },
        ));
        replaced.push((slot, slot + 8));
    }
    let moved_entry = entry.and_then(|name| moved.get(name)).copied();
    let moved_init = init.and_then(|name| moved.get(name)).copied();
    let mut has_init_routine = false;
    let mut at = 32;
    while at < image.head.len() {
        let command = read_u32_le(&image.head, at).ok_or("bad load command")?;
        let size = read_u32_le(&image.head, at + 4).ok_or("bad load command size")? as usize;
        let field = match command {
            0x8000_0028 => Some((at + 8, image.base())), // LC_MAIN
            0x1a => {
                // LC_ROUTINES_64
                has_init_routine = true;
                Some((at + 8, 0))
            }
            0x5 => Some((
                at + 16
                    + match image.head.arch64() {
                        Arch64::X86_64 => 16,
                        Arch64::Arm64 => 32,
                    } * 8,
                0,
            )),
            _ => None,
        };
        if let Some((field, base)) = field {
            if field + 8 > at + size {
                return Err("truncated entry command".into());
            }
            let address = read_u64_le(&image.head, field)
                .ok_or("bad entry address")?
                .checked_add(base)
                .ok_or("entry address overflows")?;
            if let Some((old, target)) = if command == 0x1a { moved_init } else { moved_entry } {
                if address != old {
                    return Err("entry metadata does not name the recorded entry".into());
                }
                relocated.writes.push((field as u64, (target - base).to_le_bytes().to_vec()));
            }
        }

        if size < 8 {
            return Err("invalid load command size".into());
        }
        at += size;
    }
    if moved_init.is_some() && !has_init_routine {
        return Err("the image has no initializer command".into());
    }
    Ok(replaced)
}

#[inline(always)]
fn repair_headers(mini: &Mini, image: &OutputImage, relocated: &mut Relocated) -> Result<(), String> {
    if mini.alignments_changed {
        repair_alignments(mini, image, relocated)?;
    }
    Ok(())
}

/// Publish raised alignments before signing the changed header page.
fn repair_alignments(mini: &Mini, image: &OutputImage, relocated: &mut Relocated) -> Result<(), String> {
    let mut index = 0;
    for segment in &image.segments {
        let count = read_u32_le(&image.head, segment.command + 64).ok_or("bad section count")?;
        for i in 0..count as usize {
            let header = segment.command + 72 + i * 80;
            let section = image.sections.get(index).ok_or("missing section header")?;
            index += 1;
            let out = mini
                .out_secs
                .iter()
                .find(|out| out.segname == section.segname && out.sectname == section.sectname)
                .ok_or("missing output section")?;
            let size = out.extent.visible();
            if size != section.size && bald_macho_core::section_policy(&out.segname, &out.sectname, out.flags).exact() {
                relocated.writes.push(((header + 40) as u64, size.to_le_bytes().to_vec()));
            }
            if read_u32_le(&image.head, header + 52) != Some(out.align_pow2) {
                relocated.writes.push(((header + 52) as u64, out.align_pow2.to_le_bytes().to_vec()));
            }
        }
    }
    Ok(())
}
