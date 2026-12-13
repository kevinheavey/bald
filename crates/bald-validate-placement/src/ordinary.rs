//! Derive ordinary contribution extents directly from input order.
use crate::{Error, Input, Location, Locations};
use bald_validate_elf::{Elf, Section};
use std::collections::BTreeMap;

// A suffix changes the input identity, never its output permissions.
// Reject special ordering classes before computing placement.
pub fn family(name: &[u8]) -> Option<&'static [u8]> {
    for base in [b".text".as_slice(), b".rodata", b".data.rel.ro", b".data", b".bss"] {
        if name == base {
            return Some(base);
        }
        if let Some(suffix) = name.strip_prefix(base).and_then(|n| n.strip_prefix(b".")) {
            let first = suffix.split(|&b| b == b'.').next()?;
            if first.is_empty()
                || base == b".text"
                    && matches!(first, b"hot" | b"unlikely" | b"startup" | b"exit" | b"sorted" | b"cold")
                || base == b".data" && matches!(first, b"rel" | b"relro")
            {
                return None;
            }
            return Some(base);
        }
    }
    None
}

fn ordinary(section: &Section<'_>, gc: bool, name: &[u8]) -> bool {
    let flags = if gc { section.flags & !0x20_0000 } else { section.flags };
    matches!(
        (name, section.kind, flags),
        (b".text", 1, 6) | (b".rodata", 1, 2) | (b".data" | b".data.rel.ro", 1, 3) | (b".bss", 8, 3)
    )
}

// Enumerate the admissible slot sizes using wide integers. Require the
// smallest power of two or intervening half step that covers all headroom.
fn reserved_size(size: u64) -> Result<u64, Error> {
    if size == 0 {
        return Ok(0);
    }
    let need = u128::from(size) * 3 / 2 + 48;
    (5..64)
        .flat_map(|power| [1u64 << power, 3u64 << (power - 1)])
        .find(|&capacity| u128::from(capacity) >= need)
        .ok_or_else(|| Error::Unsupported("unrepresentable text reservation".into()))
}

#[derive(Default)]
pub struct Layout {
    sizes: BTreeMap<&'static [u8], u64>,
    offsets: BTreeMap<Input, (&'static [u8], u64)>,
}

impl Layout {
    pub fn add(&mut self, id: Input, s: &Section<'_>, dead: bool, gc: bool, reserved: bool) -> Result<(), Error> {
        let align = s.align.max(1);
        let name = family(s.name).unwrap_or_default();
        if !ordinary(s, gc, name) || !align.is_power_of_two() {
            return Err(Error::Unsupported(format!("input section {id:?} {:?}", String::from_utf8_lossy(s.name))));
        }
        if dead {
            return Ok(());
        }
        let end = self.sizes.entry(name).or_default();
        let start =
            end.checked_next_multiple_of(align).ok_or_else(|| Error::Unsupported("alignment overflow".into()))?;
        let extent = if reserved && name == b".text" { reserved_size(s.size)? } else { s.size };
        *end = start.checked_add(extent).ok_or_else(|| Error::Unsupported("section extent overflow".into()))?;
        self.offsets.insert(id, (name, start));
        Ok(())
    }

    pub fn live(&self) -> impl Iterator<Item = (Input, &'static [u8])> + '_ {
        self.offsets.iter().map(|(&id, &(name, _))| (id, name))
    }

    pub fn rodata_size(&self) -> u64 {
        self.sizes.get(b".rodata".as_slice()).copied().unwrap_or_default()
    }

    /// The caller checks generated sections and any pooled read-only tail separately.
    pub fn locate(
        mut self,
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        gc: bool,
        pooled_size: Option<u64>,
        generated: impl Fn(&[u8]) -> bool,
    ) -> Result<Locations, Error> {
        if let Some(size) = pooled_size {
            self.sizes.insert(b".rodata", size);
        }
        let mut sections = BTreeMap::new();
        for (idx, s) in image.sections.iter().enumerate() {
            if s.flags & 2 == 0 {
                continue;
            }
            if matches!(s.name, b".eh_frame" | b".eh_frame_hdr" | b".note.gnu.property") || generated(s.name) {
                continue;
            }
            if !(ordinary(s, gc, s.name) || pooled_size.is_some() && s.name == b".rodata" && s.flags & 0x32 == 0x32) {
                return Err(Error::Contradiction(format!("unexpected allocated output section {idx}")));
            }
            let Some((&name, &size)) = self.sizes.get_key_value(s.name) else {
                if s.size == 0 {
                    continue;
                }
                return Err(Error::Contradiction(format!("unexplained output section {idx}")));
            };
            if s.size != size || sections.insert(name, idx).is_some() {
                return Err(Error::Contradiction(format!(
                    "duplicate or wrong extent for {:?}",
                    String::from_utf8_lossy(name)
                )));
            }
        }
        for (&name, &size) in &self.sizes {
            if size != 0 && !sections.contains_key(name) {
                return Err(Error::Contradiction(format!("missing output {:?}", String::from_utf8_lossy(name))));
            }
        }
        let mut locations = Locations::new();
        for (&(file, idx), &(name, offset)) in &self.offsets {
            let s = objects[file].sections[idx];
            if let Some(&output) = sections.get(name) {
                let address = image.sections[output]
                    .addr
                    .checked_add(offset)
                    .ok_or_else(|| Error::Contradiction("address overflow".into()))?;
                if !address.is_multiple_of(s.align.max(1)) {
                    return Err(Error::Contradiction(format!("input {file}, section {idx}: misaligned")));
                }
                locations.insert((file, idx), Location { output, address });
            }
        }
        Ok(locations)
    }
}

#[cfg(test)]
mod tests {
    use super::reserved_size;

    #[test]
    fn reservations_use_the_smallest_fitting_slot() {
        for (bytes, capacity) in [(0, 0), (1, 64), (11, 64), (12, 96), (32, 96), (33, 128), (54, 192)] {
            assert_eq!(reserved_size(bytes), Ok(capacity));
        }
        assert_eq!(reserved_size((1 << 63) - 32), Ok(3 << 62));
        assert!(reserved_size((1 << 63) - 31).is_err());
        assert!(reserved_size(u64::MAX).is_err());
    }
}
