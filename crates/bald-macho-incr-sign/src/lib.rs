use bald_binary_read::endian::{Be, ByteOrder};
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_image::overlay::{LinkeditOverlay, PAGE};
use bald_macho_incr_linkedit::linkedit::Tail;
use bald_macho_sign::pages::{changed_hash_slots, hash_runs};
use std::fs::File;

/// What the old signature says that a new one must repeat.
struct OldSignature {
    identifier: String,
    exec_base: u64,
    exec_limit: u64,
    main_binary: bool,
    hash_offset: usize,
    hashes: Vec<[u8; 32]>,
}

fn old_signature(blob: &[u8]) -> Option<OldSignature> {
    if Be::read::<u32>(blob, 0)? != 0xfade_0cc0 || Be::read::<u32>(blob, 12)? != 0 {
        return None;
    }
    let at = Be::read::<u32>(blob, 16)? as usize;
    let directory = blob.get(at..)?;
    if Be::read::<u32>(directory, 0)? != 0xfade_0c02 || directory.get(36) != Some(&32) {
        return None;
    }
    let identifier_at = Be::read::<u32>(directory, 20)? as usize;
    let identifier = directory.get(identifier_at..)?;
    let identifier = &identifier[..identifier.iter().position(|&byte| byte == 0)?];
    let hashes_at = Be::read::<u32>(directory, 16)? as usize;
    let slots = Be::read::<u32>(directory, 28)? as usize;
    let hashes = directory.get(hashes_at..)?.get(..slots.checked_mul(32)?)?.as_chunks::<32>().0.to_vec();
    Some(OldSignature {
        identifier: String::from_utf8_lossy(identifier).into_owned(),
        exec_base: Be::read::<u64>(directory, 64)?,
        exec_limit: Be::read::<u64>(directory, 72)?,
        main_binary: Be::read::<u64>(directory, 80)? & 1 != 0,
        hash_offset: at + hashes_at,
        hashes,
    })
}

/// Signed bytes and full zero pages whose holes preserve the signed image.
pub struct Signed {
    pub bytes: Vec<u8>,
    /// Writes relative to the start of the signature.
    pub runs: Vec<std::ops::Range<usize>>,
    pub zeros: Vec<(u64, u64)>,
}

/// The new signature, with the commands that locate it and the image's new
/// UUID already written to `overlay`.
pub fn sign(
    par: &bald_par::Par,
    file: &File,
    image: &OutputImage,
    overlay: &mut LinkeditOverlay<'_, '_>,
    tail: &Tail,
    cached: &mut Vec<[u8; 32]>,
) -> Result<Signed, String> {
    let unsigned = image.signature.command == 0;
    let old = if unsigned {
        if cached.len() != (image.file_len.div_ceil(PAGE)) as usize {
            return Err("unsigned image page hashes are missing".into());
        }
        OldSignature {
            identifier: String::new(),
            exec_base: 0,
            exec_limit: 0,
            main_binary: false,
            hash_offset: 0,
            hashes: std::mem::take(cached),
        }
    } else {
        let (offset, size) = (image.signature.offset as usize, image.signature.size as usize);
        let old = match overlay.map() {
            Some(map) => map.get(offset..).and_then(|bytes| bytes.get(..size)).and_then(old_signature),
            None => OutputImage::read_at(file, offset as u64, size).as_deref().and_then(old_signature),
        };
        old.ok_or("the image's signature is not one bald wrote")?
    };
    let code_limit = tail.code_limit;
    let slots = code_limit.div_ceil(PAGE) as usize;
    let size = if unsigned {
        0
    } else {
        bald_macho_sign::signature_size(&old.identifier, slots).map_err(|error| error.to_string())?
    };
    let end = code_limit + size as u64;
    // The commands first: they are on the pages the hashes cover.
    let write = |overlay: &mut LinkeditOverlay<'_, '_>, at: usize, bytes: &[u8]| -> Result<(), String> {
        overlay.write(at as u64, bytes).map_err(|_| "a load command cannot be written".into())
    };
    if !unsigned {
        write(overlay, image.signature.command + 8, &(code_limit as u32).to_le_bytes())?;
        write(overlay, image.signature.command + 12, &(size as u32).to_le_bytes())?;
    }
    let linkedit = image.segment("__LINKEDIT").ok_or("the image has no __LINKEDIT")?;
    let filesize = end - linkedit.fileoff;
    write(overlay, linkedit.command + 32, &filesize.next_multiple_of(image.head.arch().page()).to_le_bytes())?;
    write(overlay, linkedit.command + 48, &filesize.to_le_bytes())?;

    // Page hashes with the UUID zero, from which the UUID derives.
    let uuid_page = image.uuid_field as u64 / PAGE;
    if (image.uuid_field as u64 + 16).div_ceil(PAGE) - 1 != uuid_page {
        return Err("the UUID straddles a page".into());
    }
    overlay.write(image.uuid_field as u64, &[0; 16]).map_err(|_| "the UUID cannot be written")?;
    // A page keeps its old hash if the patch left it as it was and the old
    // signature covered as much of it.
    let old_limit = u64::from(image.signature.offset);
    let mut hashes = old.hashes;
    let stable = !unsigned
        && code_limit == old_limit
        && size == image.signature.size as usize
        && slots == hashes.len()
        && old.hash_offset == size - slots * 32;
    let fresh = changed_hash_slots(
        old_limit,
        code_limit,
        hashes.len(),
        uuid_page as usize,
        overlay.changed().map(|(index, _)| index as usize),
    );
    hashes.resize(slots, [0; 32]);
    // Changed pages and a shortened/extended final extent get new hashes;
    // all other slots keep the already verified predecessor's hashes.
    for &index in &fresh {
        if overlay.page_bytes(index as u64).is_none() {
            overlay.page_mut(index as u64).ok_or("a page cannot be read")?;
        }
    }
    let hash_pages = || {
        use rayon::prelude::*;
        (par.iter(&fresh))
            .map(|&index| {
                let start = index as u64 * PAGE;
                let len = (code_limit - start).min(PAGE) as usize;
                let page = overlay.page_bytes(index as u64).ok_or("a page cannot be read")?;
                Ok((index, bald_sha256::sha256(page.get(..len).ok_or("a page is short")?)))
            })
            .collect::<Result<Vec<_>, String>>()
    };
    // Keep the old hashes only for recomputed slots. Compare them after
    // the final UUID has been filled in and its page hashed again.
    let mut previous = hash_pages()?;
    for (index, hash) in &mut previous {
        std::mem::swap(&mut hashes[*index], hash);
    }
    let uuid = bald_macho_finish_emit::uuid_from_page_hashes(&hashes);
    overlay.write(image.uuid_field as u64, &uuid).map_err(|_| "the UUID cannot be written")?;
    let len = (code_limit - uuid_page * PAGE).min(PAGE) as usize;
    let page = overlay.page_bytes(uuid_page).ok_or("a page cannot be read")?;
    hashes[uuid_page as usize] = bald_sha256::sha256(page.get(..len).ok_or("a page is short")?);
    if unsigned {
        *cached = hashes;
        return Ok(Signed { bytes: Vec::new(), runs: Vec::new(), zeros: Vec::new() });
    }
    let blob = bald_macho_sign::build_with_hashes(
        &old.identifier,
        end as usize,
        code_limit,
        old.exec_base,
        old.exec_limit,
        old.main_binary,
        &hashes,
    )
    .map_err(|error| error.to_string())?;
    if blob.len() != size {
        return Err("the new signature is not the size planned".into());
    }
    let zeros =
        if cfg!(target_os = "macos") { bald_macho_sign::pages::zero_ranges(&hashes, code_limit) } else { Vec::new() };
    // Rewrite the canonical header. When the slot array stayed put,
    // the only other writes are runs of freshly changed hashes.
    let mut runs = Vec::new();
    if stable {
        let start = old.hash_offset;
        runs.push(0..start);
        for run in hash_runs(&hashes, &previous) {
            runs.push(start + run.start * 32..start + run.end * 32);
            // Bound the number of short writes on a fragmented patch.
            if runs.len() >= size.div_ceil(PAGE as usize) {
                runs.clear();
                break;
            }
        }
    }
    if runs.is_empty() {
        runs.push(0..size);
    }
    Ok(Signed { bytes: blob, runs, zeros })
}
