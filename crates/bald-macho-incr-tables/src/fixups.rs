// Re-chain the chained fixups of every page a patch touches: the image's
// other pointers on those pages keep their encoding, the changed objects'
// old ones go, and their new ones join the page's chain.

use crate::relocate::Fixup;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_chain_encoding::{
    DYLD_CHAINED_PTR_START_NONE, ImportRecordId, PreparedFixupKind, Stride, inline_bind_addend_fits, join_link, pack,
    pack_arm64e, split_link,
};
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_image::overlay::Overlay;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;

// Prepared offsets belong to this blob. Extending the imports suffix
// cannot move the preceding page directories.
struct Directory<'a> {
    segments: Vec<bald_macho_incr_chain_pages::SegmentStarts>,
    blob: &'a mut Vec<u8>,
}
impl Directory<'_> {
    fn chains(&self, index: usize, page: u64) -> Result<bald_macho_incr_chain_pages::PageChains<'_>, String> {
        self.segments[index].chains(self.blob, page)
    }
    fn set_start(&mut self, index: usize, page: u64, start: u16) {
        Le::put_at::<u16>(self.blob, self.segments[index].starts + page as usize * 2, start);
    }
}

/// Rewrite `blob`'s page starts and `overlay`'s pages so that every pointer
/// in `freed` (address ranges the changed objects held) leaves its page's
/// chain and every one of `fixups` joins it.
pub fn rechain(
    blob: &mut Vec<u8>,
    image: &OutputImage,
    overlay: &mut Overlay<'_, '_>,
    freed: &[(u64, u64)],
    fixups: &[(u64, Fixup)],
    strengths: &FxHashMap<String, bool>,
) -> Result<(), String> {
    bald_macho_incr_chain_imports::set_strengths(blob, strengths)?;
    let base = image.base();
    let segments = bald_macho_incr_chain_pages::prepare(blob, image, fixups.iter().map(|(at, _)| *at))?;
    let mut directory = Directory { segments, blob };
    let pages = {
        let segments = &directory.segments;
        let mut page_of = bald_macho_incr_chain_pages::lookup(segments, base);
        // One request per semantic import record, not one per pointer site.
        // A dense pointer array can contain millions of identical bindings.
        let mut requests = Vec::new();
        let mut request_index = FxHashMap::default();
        let mut binding_requests = Vec::new();
        for (address, fixup) in fixups {
            if let Fixup::Bind { name, ordinal, weak, addend, auth } = fixup {
                let page = page_of(*address).ok_or("a bind lies outside chain starts")?;
                let inline = inline_bind_addend_fits(segments[page.0.index()].arm64e, *auth, *addend);
                let record_addend = if inline { 0 } else { *addend };
                let key = (name.as_slice(), *ordinal, *weak, record_addend);
                let index = match request_index.entry(key) {
                    std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
                    std::collections::hash_map::Entry::Vacant(entry) => {
                        let index = u32::try_from(requests.len()).map_err(|_| "too many chained import requests")?;
                        entry.insert(index);
                        requests.push(bald_macho_incr_chain_imports::Request {
                            name,
                            ordinal: *ordinal,
                            weak: *weak,
                            record_addend,
                        });
                        index
                    }
                };
                binding_requests.push(index);
            }
        }
        let bindings = bald_macho_incr_chain_imports::extend(directory.blob, &requests)?;
        let mut binding_requests = binding_requests.into_iter();
        let mut pages: BTreeMap<(bald_macho_incr_chain_pages::StartsIndex, u64), Vec<(u64, u64)>> = BTreeMap::new();
        for &(start, end) in freed {
            let mut address = start;
            while address < end {
                let next = if let Some(page) = page_of(address) {
                    pages.entry(page).or_default();
                    let segment = &segments[page.0.index()];
                    base.checked_add(segment.offset)
                        .and_then(|at| (page.1 + 1).checked_mul(segment.page_size)?.checked_add(at))
                } else {
                    (address / 0x1000 + 1).checked_mul(0x1000)
                };
                address = next.filter(|&next| next > address).ok_or("fixup page address overflows")?;
            }
        }
        for (address, fixup) in fixups {
            let page = page_of(*address).ok_or("a changed object's pointer is where the image has no fixups")?;
            let segment = &segments[page.0.index()];
            let (kind, auth) = match fixup {
                Fixup::Rebase { target, auth } => (PreparedFixupKind::Rebase { target: *target }, *auth),
                Fixup::Bind { addend, auth, .. } => {
                    let inline = inline_bind_addend_fits(segment.arm64e, *auth, *addend);
                    let index = binding_requests.next().ok_or("a bind has no import request")? as usize;
                    let record = *bindings.get(index).ok_or("a bind has no import record")?;
                    // Both formats the full link writes (DYLD_CHAINED_PTR_64_OFFSET
                    // and ARM64E_USERLAND24) carry a 24-bit import ordinal.
                    if record >= 1 << 24 {
                        return Err("too many chained imports for the pointer format".into());
                    }
                    (
                        PreparedFixupKind::Bind {
                            record: ImportRecordId::new(record),
                            addend: if inline { *addend } else { 0 },
                        },
                        *auth,
                    )
                }
            };
            if !segment.arm64e && auth.is_some() {
                return Err("authenticated pointer requires arm64e chains".into());
            }
            let packed = if segment.arm64e { pack_arm64e(kind, auth, Stride::END) } else { pack(kind, Stride::END) }
                .map_err(|error| error.to_string())?;
            pages.entry(page).or_default().push((*address, packed));
        }
        pages
    };
    let freed = bald_macho_incr_image::ranges::Ranges::new(freed);
    let freed_contains = |address: u64| freed.contains(address);
    for ((segment_index, page), added) in pages {
        let segment = &directory.segments[segment_index.index()];
        let stride = if segment.arm64e { 8 } else { 4 };

        let page_address = base + segment.offset + page * segment.page_size;
        // A zerofill page, which a freed range may reach, holds no pointers.
        let Some(file) = image.file_offset(page_address) else {
            if added.is_empty() {
                continue;
            }
            return Err("a fixup page lies outside the file".into());
        };
        // The page's other pointers keep their value, without their link.
        // The chain is walked as the file holds it: a new atom in a freed
        // slot may already have overwritten a link.
        let mut entries: BTreeMap<u64, u64> = BTreeMap::new();
        for start in directory.chains(segment_index.index(), page)? {
            let mut offset = u64::from(start?);
            if offset >= segment.page_size {
                return Err("chain start lies outside its page".into());
            }
            loop {
                let mut bytes = [0; 8];
                overlay.read_original(file + offset, &mut bytes).ok_or("a fixup lies outside the file")?;
                let (payload, next) = split_link(u64::from_le_bytes(bytes), segment.arm64e);
                if !freed_contains(page_address + offset) {
                    entries.insert(offset, payload);
                }
                if next == 0 {
                    break;
                }
                offset += next * stride;
                if offset >= segment.page_size {
                    return Err("a fixup chain leaves its page".into());
                }
            }
        }
        for (address, packed) in added {
            entries.insert(address - page_address, packed);
        }
        let offsets: Vec<u64> = entries.keys().copied().collect();
        let start = relink(
            &offsets,
            segment.arm64e,
            |offset| entries[&offset],
            |offset, value| overlay.write(file + offset, &value.to_le_bytes()),
        )?;
        directory.set_start(segment_index.index(), page, start);
    }
    Ok(())
}

// Offsets are the sorted keys after dropping freed entries and inserting
// replacements. Link each payload to its immediate successor in that order.
#[inline(always)]
fn relink(
    offsets: &[u64],
    arm64e: bool,
    lookup: impl Fn(u64) -> u64,
    mut write: impl FnMut(u64, u64) -> Option<()>,
) -> Result<u16, &'static str> {
    let stride = if arm64e { 8 } else { 4 };
    for (index, &offset) in offsets.iter().enumerate() {
        let next = offsets.get(index + 1).map_or(0, |&following| (following - offset) / stride);
        let error = "a fixup chain cannot reach its next pointer";
        if offset % stride != 0 {
            return Err(error);
        }
        let payload = lookup(offset);
        let value = if arm64e {
            join_link(payload, Stride::<true>::checked(next).ok_or(error)?)
        } else {
            join_link(payload, Stride::<false>::checked(next).ok_or(error)?)
        };
        write(offset, value).ok_or("a fixup lies outside the file")?;
    }
    let start = offsets.first().map_or(DYLD_CHAINED_PTR_START_NONE, |&offset| offset as u16);

    Ok(start)
}
