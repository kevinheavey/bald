use anyhow::{Context, Result};
use bald_elf_types::SHF_ALLOC;
use bald_error::implementation::integer_context as int_context;
use bald_layout_merge_types::OutputSection;
use std::path::Path;

/// A load image that either fits at the front of the completed ELF or
/// owns a separate buffer for a layout that cannot be packed in place.
pub enum Image {
    Prefix(usize),
    Buffer(Vec<u8>),
    /// Sections whose load addresses are far apart.
    Sparse(Sparse),
}

/// Zeros between sections from which holes are cheaper than a buffer. Flash
/// and RAM addresses alone can be hundreds of megabytes apart.
const SPARSE_GAPS: u64 = 1 << 20;

/// A raw image as its sections' bytes, in the order they are written, and the
/// length of the file whose other bytes are zero.
pub struct Sparse {
    pub len: u64,
    pub runs: Vec<(u64, Vec<u8>)>,
    too_far: String,
}

impl Sparse {
    /// Name the sections that stretch the image if no file can be this long
    /// (GNU ld PR 25151: a far -Ttext with a default-placed note).
    pub fn explain<T>(&self, resized: std::io::Result<T>) -> Result<T> {
        resized.with_context(|| self.too_far.clone())
    }
}

/// GNU ld writes an INFO, COPY or DSECT section only for allocated inputs:
/// one of comments or debug data, often at address 0, is not in the image.
fn loaded(o: &&OutputSection) -> bool {
    o.flags & SHF_ALLOC != 0 && !o.is_nobits() && o.size > 0 && (!o.inputs.binary_only() || o.allocated_script_inputs())
}

fn ranges(outsecs: &[OutputSection]) -> Vec<(u64, u64, u64)> {
    let mut parts: Vec<_> = outsecs.iter().filter(loaded).map(|o| (o.lma.get(), o.offset.get(), o.size)).collect();
    parts.sort_unstable();
    parts
}

/// `path` is where the ELF image is now: its working file while staged.
pub fn write_binary_image(path: &Path, outsecs: &[OutputSection]) -> Result<()> {
    let parts = ranges(outsecs);
    if parts.is_empty() {
        std::fs::write(path, [])?;
        return Ok(());
    }
    let (base, image_len) = binary_image_span(&parts)?;
    let elf = std::fs::read(path).with_context(|| format!("re-reading {}", path.display()))?;
    let image = assemble(&elf, outsecs, &parts, base, image_len)?;
    std::fs::write(path, &image).with_context(|| format!("writing {}", path.display()))?;
    Ok(())
}

/// Pack the loadable sections after the last edit to the ELF image,
/// including its build ID. Never read a second copy of the file.
pub fn pack(elf: &mut [u8], outsecs: &[OutputSection]) -> Result<Image> {
    let parts = ranges(outsecs);
    if parts.is_empty() {
        return Ok(Image::Prefix(0));
    }
    let (base, len) = binary_image_span(&parts)?;
    if compact(elf, &parts, base) {
        Ok(Image::Prefix(len))
    } else if (len as u64).saturating_sub(parts.iter().map(|part| part.2).sum()) >= SPARSE_GAPS {
        let run = |&(lma, offset, size): &(u64, u64, u64)| Ok((lma - base, source(elf, offset, size)?.to_vec()));
        Ok(Image::Sparse(Sparse {
            len: len as u64,
            runs: parts.iter().map(run).collect::<Result<_>>()?,
            too_far: too_far(outsecs, &parts, base, len),
        }))
    } else {
        Ok(Image::Buffer(assemble(elf, outsecs, &parts, base, len)?))
    }
}

/// The sorted ranges have a checked LMA span. If destinations are
/// disjoint and move only left, each write (including its preceding
/// gap) ends before every later source. Validate the entire sequence
/// before moving anything, as the fallback needs the original bytes.
fn compact(elf: &mut [u8], parts: &[(u64, u64, u64)], base: u64) -> bool {
    let mut end = 0;
    for &(lma, offset, size) in parts {
        let at = lma - base;
        if at < end || at > offset || offset.checked_add(size).is_none_or(|to| to > elf.len() as u64) {
            return false;
        }
        end = at + size;
    }
    let mut cursor = 0;
    for &(lma, offset, size) in parts {
        let at = (lma - base) as usize;
        elf[cursor..at].fill(0);
        elf.copy_within(offset as usize..(offset + size) as usize, at);
        cursor = at + size as usize;
    }
    true
}

fn source(elf: &[u8], offset: u64, size: u64) -> Result<&[u8]> {
    let from = usize::try_from(offset).map_err(|e| int_context(e, "raw image source offset exceeds address space"))?;
    let to = usize::try_from(offset.checked_add(size).context("raw image source range overflows")?)
        .map_err(|e| int_context(e, "raw image source end exceeds address space"))?;
    elf.get(from..to).context("raw image section extends past the ELF file")
}

/// Name the sections whose load addresses stretch the image.
fn too_far(outsecs: &[OutputSection], parts: &[(u64, u64, u64)], base: u64, image_len: usize) -> String {
    let low = outsecs.iter().filter(loaded).min_by_key(|o| o.lma.get()).map(|o| o.name.as_ref());
    let high =
        outsecs.iter().filter(loaded).max_by_key(|o| o.lma.get().saturating_add(o.size)).map(|o| o.name.as_ref());
    let name = |name: Option<&[u8]>| String::from_utf8_lossy(name.unwrap_or_default()).into_owned();
    let end = parts.iter().map(|&(lma, _, size)| lma.saturating_add(size)).max().unwrap_or(base);
    format!(
        "cannot write a raw binary image of {image_len:#x} bytes: section `{}' loads at {base:#x} but section \
         `{}' ends at {end:#x}",
        name(low),
        name(high),
    )
}

fn assemble(
    elf: &[u8],
    outsecs: &[OutputSection],
    parts: &[(u64, u64, u64)],
    base: u64,
    image_len: usize,
) -> Result<Vec<u8>> {
    let mut image = Vec::new();
    if image.try_reserve_exact(image_len).is_err() {
        anyhow::bail!(too_far(outsecs, parts, base, image_len));
    }
    image.resize(image_len, 0);
    for &(lma, offset, size) in parts {
        let at = usize::try_from(lma - base).map_err(|e| int_context(e, "raw image LMA exceeds address space"))?;
        let image_end = at
            .checked_add(usize::try_from(size).map_err(|e| int_context(e, "raw image section is too large"))?)
            .context("raw image destination range overflows")?;
        let destination = image.get_mut(at..image_end).context("raw image section extends past the image")?;
        destination.copy_from_slice(source(elf, offset, size)?);
    }
    Ok(image)
}

/// Overall LMA span of a sorted, non-empty raw-image section list.
pub fn binary_image_span(parts: &[(u64, u64, u64)]) -> Result<(u64, usize)> {
    let base = parts[0].0;
    let end = parts.iter().try_fold(base, |end, &(lma, _, size)| {
        Ok::<_, anyhow::Error>(end.max(lma.checked_add(size).context("raw image LMA range overflows")?))
    })?;
    let len = usize::try_from(end - base).map_err(|e| int_context(e, "raw binary image exceeds address space"))?;
    Ok((base, len))
}

#[cfg(test)]
mod tests {
    use super::{binary_image_span, compact};

    #[test]
    fn left_moves_preserve_overlapping_sources_and_clear_gaps() {
        let mut elf = *b"abcdefghijABCDEFGHIJ";
        let parts = [(0x10, 2, 7), (0x19, 10, 5), (0x1e, 16, 2)];
        let (base, len) = binary_image_span(&parts).unwrap();
        assert!(compact(&mut elf, &parts, base));
        assert_eq!(&elf[..len], b"cdefghi\0\0ABCDEGH");
    }

    #[test]
    fn a_late_conflict_or_invalid_source_leaves_every_byte_intact() {
        for last in [(3, 6, 2), (6, 2, 2), (6, 9, 2), (6, u64::MAX, 2)] {
            let mut elf = *b"0123456789";
            assert!(!compact(&mut elf, &[(0, 1, 4), last], 0));
            assert_eq!(elf, *b"0123456789");
        }
    }
}
