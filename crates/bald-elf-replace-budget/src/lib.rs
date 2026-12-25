//! The budgets a patch is held to: no more objects or bytes than it lays
//! out sooner than a full link writes the image.

use bald_elf_replace_elf::{SECTION_SIZE, u16_at, u32_at, u64_at};
use bald_elf_types::{SHF_ALLOC, SHF_COMPRESSED};
use bald_fast_relink_plan::{ChangedInput, ForeignChanges};
use bald_input_cache_format::Loaded;

/// Whether `rustc` drove the link the cache records: its objects cost a
/// patch more for their size than a C compiler's, and a full link less.
pub fn rustc(loaded: &Loaded<'_>) -> bool {
    let direct = loaded.index.keys().filter(|key| !key.contains(&b'(')).filter_map(|key| std::str::from_utf8(key).ok());
    direct.into_iter().any(|path| matches!(bald_input_name::stable_input_name(path), std::borrow::Cow::Owned(_)))
}
/// Most edits fit both budgets. Identifying a Rust build scans every
/// direct input and is needed only when the applicable limit matters.
fn exceeded<T: Ord + Copy>(amount: T, native: T, rust: T, is_rust: impl FnOnce() -> bool) -> Option<T> {
    if amount <= native.min(rust) {
        return None;
    }
    let limit = if native != rust && is_rust() { rust } else { native };
    (amount > limit).then_some(limit)
}
/// Fail if `objects` are more than a patch of an image of `size` bytes
/// lays out sooner than a link writes it (`replace_sooner_objects`).
pub fn fewer(objects: usize, size: usize, loaded: &Loaded<'_>) -> Result<(), String> {
    let budget = |rust| bald_performance_policy::fast_relink::PRODUCTION.replace_sooner_objects(size as u64, rust);
    match exceeded(objects, budget(false), budget(true), || rustc(loaded)) {
        Some(most) => {
            Err(format!("the edit changes {objects} objects, more than {most}, which a full link places sooner"))
        }
        None => Ok(()),
    }
}
/// The loose objects an edit rebuilt.
pub fn loose(changes: &ForeignChanges) -> impl Iterator<Item = &[u8]> + Clone {
    let loose = |file: &&ChangedInput| !file.data.starts_with(b"!<arch>\n");
    changes.files.iter().filter(loose).map(|file| file.data)
}
/// Whether a changed input is an ELF shared library, of either byte order.
pub fn library(file: &[u8]) -> bool {
    file.starts_with(b"\x7fELF") && matches!(file.get(16..18), Some([3, 0] | [0, 3]))
}
/// Why the cache has no placements for an object of an image whose sections have these flags.
pub fn unrecorded(mut sections: impl Iterator<Item = u64>) -> &'static str {
    // A compiler driver given `-gz` hands it to the link too.
    if sections.any(|flags| flags & (SHF_ALLOC | SHF_COMPRESSED) == SHF_COMPRESSED) {
        "the output's debug sections are compressed (--compress-debug-sections or -gz)"
    } else {
        "a changed object's cache record is unreadable"
    }
}
/// What a small image is taken to be longer than it is.
const ROOM: usize = 2 << 20;

/// The bytes of `object` as the budget of a patch of an image of `size`
/// bytes counts them. A patch spends its time on sections, symbols and
/// relocations of code and data. It moves debug information as a whole:
/// eight bytes of that count as one. A full link of a small image takes
/// little longer than reading the edit does, so below 8 MiB what is left
/// counts for more, up to what the object has. (Measured: 16 objects of
/// `g++ -g -O0`, 2.8 MiB, in an image of 8 MiB took a patch 13 ms and a full
/// link 18; one of 1.5 MiB in an image of 2 took a patch 16 and a full link
/// 10.) Those images had room for patches that small ones no longer get
/// (`bald_elf_replace_first`), and one patched before up to 4 MiB of it:
/// [`ROOM`] counts for that, or the same edits would link in full.
pub fn cost(object: &[u8], size: usize) -> usize {
    let debug = debug_bytes(object).unwrap_or(0).min(object.len());
    let counted = (object.len() - debug / 8 * 7) as u128;
    (counted * (8 << 20) / size.saturating_add(ROOM).min(8 << 20) as u128).min(object.len() as u128) as usize
}
/// The bytes of the debug sections of an ELF object and their relocations.
/// One that is compressed is larger than it says, and does not count.
fn debug_bytes(object: &[u8]) -> Option<usize> {
    if !object.starts_with(b"\x7fELF\x02\x01") {
        return None;
    }
    let headers = object.get(usize::try_from(u64_at(object, 40)?).ok()?..)?;
    let headers = headers.get(..usize::from(u16_at(object, 60)?) * SECTION_SIZE)?;
    let names = headers.get(usize::from(u16_at(object, 62)?) * SECTION_SIZE..)?;
    let names = object.get(usize::try_from(u64_at(names, 24)?).ok()?..)?;
    let mut total = 0;
    for header in headers.as_chunks::<SECTION_SIZE>().0 {
        let (flags, size) = (u64_at(header, 8)?, usize::try_from(u64_at(header, 32)?).ok()?);
        // Few sections are large: the names of the others are not read.
        if size < 256 || flags & (SHF_ALLOC | SHF_COMPRESSED) != 0 {
            continue;
        }
        let name = names.get(u32_at(header, 0)? as usize..)?;
        if name.strip_prefix(b".rela").unwrap_or(name).starts_with(b".debug_") {
            total += size;
        }
    }
    Some(total)
}
/// How the budget of the link `loaded` records counts an object's bytes: as
/// they are for `rustc`'s, whose limit was measured so.
pub fn weigher(loaded: &Loaded<'_>, size: usize) -> impl Fn(&[u8]) -> usize {
    let rustc = rustc(loaded);
    move |object| if rustc { object.len() } else { cost(object, size) }
}
/// An edit that rebuilds more than a patch places sooner than a link is told
/// so before anything of the image or its cache is read: that took a fifth
/// of a second of such an edit's full link.
pub fn sooner<'a>(
    objects: impl Iterator<Item = &'a [u8]> + Clone,
    size: usize,
    rustc: impl Fn() -> bool,
) -> Result<(), String> {
    let mut bytes = objects.clone().map(<[u8]>::len).sum::<usize>();
    let budget = |rust| bald_performance_policy::fast_relink::PRODUCTION.replace_sooner_bytes(size as u64, rust);
    if bytes as u64 > budget(false) && !rustc() {
        bytes = objects.map(|object| cost(object, size)).sum();
    }
    match exceeded(bytes as u64, budget(false), budget(true), rustc) {
        Some(_) => Err(format!(
            "the edit changes {} MiB of objects in an image of {} MiB, which a full link places sooner",
            bytes >> 20,
            size >> 20
        )),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_library_is_told_from_an_object() {
        let file = |order: u8, kind: [u8; 2]| {
            let mut file = [0; 64];
            file[..6].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, order]);
            file[16..18].copy_from_slice(&kind);
            file
        };
        assert!(library(&file(1, [3, 0])) && library(&file(2, [0, 3])));
        assert!(!library(&file(1, [1, 0])) && !library(&file(2, [0, 1])));
        assert!(!library(b"\x7fELF") && !library(b"BC\xc0\xde"));
    }

    /// An object of sections with these names, flags and sizes, which are not
    /// there, and `rest` bytes more.
    fn object(sections: &[(&str, u64, u64)], rest: usize) -> Vec<u8> {
        let mut names = vec![0];
        let mut headers = Vec::new();
        for &(name, flags, size) in sections.iter().chain(&[(".shstrtab", 0, 0)]) {
            let mut header = [0; SECTION_SIZE];
            header[..4].copy_from_slice(&(names.len() as u32).to_le_bytes());
            header[8..16].copy_from_slice(&flags.to_le_bytes());
            header[24..32].copy_from_slice(&64u64.to_le_bytes());
            header[32..40].copy_from_slice(&size.to_le_bytes());
            headers.extend(header);
            names.extend(name.as_bytes());
            names.push(0);
        }
        let mut object = vec![0; 64];
        object[..6].copy_from_slice(b"\x7fELF\x02\x01");
        object[40..48].copy_from_slice(&(64 + names.len() as u64).to_le_bytes());
        object[60..62].copy_from_slice(&(sections.len() as u16 + 1).to_le_bytes());
        object[62..64].copy_from_slice(&(sections.len() as u16).to_le_bytes());
        object.extend(names);
        object.extend(headers);
        object.resize(object.len() + rest, 0);
        object
    }

    #[test]
    fn debug_information_costs_an_eighth() {
        let cost = |object: &[u8]| super::cost(object, 8 << 20);
        let plain = object(&[(".text", SHF_ALLOC, 8000), (".debugger", 0, 800)], 80_000);
        assert_eq!(cost(&plain), plain.len());
        let sections = [(".debug_info", 0, 8000), (".rela.debug_info", 64, 16000), (".debug_str", 48, 800)];
        let debug = object(&sections, 80_000);
        assert_eq!(cost(&debug), debug.len() - 24_800 / 8 * 7);
        let packed = object(&[(".debug_info", SHF_COMPRESSED, 8000)], 80_000);
        assert_eq!(cost(&packed), packed.len());
        // Sizes past the file, a table past it and other files.
        let odd = object(&[(".debug_info", 0, 1 << 40)], 0);
        assert_eq!(cost(&odd), odd.len() - odd.len() / 8 * 7);
        for data in [&plain[..70], b"", b"!<arch>\n"] {
            assert_eq!(cost(data), data.len());
        }
        // Of a smaller image it costs more, and never more than its size.
        let eighth = cost(&debug);
        assert_eq!(super::cost(&debug, 1 << 30), eighth);
        assert_eq!(super::cost(&debug, 5 << 20), eighth * 8 / 7);
        for size in [0, 1 << 20] {
            assert_eq!(super::cost(&debug, size), debug.len());
        }
    }
}
