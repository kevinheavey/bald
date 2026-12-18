//! Derive ordinary contribution extents directly from input order.
use crate::{Error, Input, Location, Locations};
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Section, parse};
use bald_validate_section_family::{family, member, special_text_rank};
use std::collections::BTreeMap;

// Canonical multi-byte x86 NOPs up to 10 bytes, with the largest first.
const NOPS: [&[u8]; 11] = [
    &[],
    &[0x90],
    &[0x66, 0x90],
    &[0x0f, 0x1f, 0],
    &[0x0f, 0x1f, 0x40, 0],
    &[0x0f, 0x1f, 0x44, 0, 0],
    &[0x66, 0x0f, 0x1f, 0x44, 0, 0],
    &[0x0f, 0x1f, 0x80, 0, 0, 0, 0],
    &[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
    &[0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
    &[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
];

/// A caller-proved x86-64 alignment gap can be filled with INT3 or
/// canonical NOPs. This does not establish the length of the gap.
pub fn code_alignment_padding(gap: &[u8]) -> bool {
    gap.iter().all(|&b| b == 0xcc) || gap.chunks(10).all(|c| c == NOPS[c.len()])
}

fn ordinary(section: &Section<'_>, gc: bool, name: &[u8]) -> bool {
    if name == b".debug_gdb_scripts" {
        return gc
            && section.kind == 1
            && section.flags == 0x32
            && section.align == 1
            && section.entsize == 1
            && section.info == 0
            && section.link == 0
            && matches!(section.data, [1, path @ .., 0] if !path.is_empty() && !path.contains(&0));
    }
    if name == b".note.stapsdt" {
        return section.kind == 7
            && section.flags == 0
            && section.addr == 0
            && section.align == 4
            && section.entsize == 0
            && section.info == 0
            && section.link == 0
            && !section.data.is_empty();
    }
    let flags = if gc { section.flags & !0x20_0000 } else { section.flags };
    matches!(
        (name, section.kind, flags),
        (b".text" | b".init" | b".fini", 1, 6)
            | (b".rodata", 1, 2 | 0x82)
            | (b".gcc_except_table" | b".stapsdt.base", 1, 2)
            | (
                b".note.ABI-tag" | bald_validate_elf::properties::TOOLKIT | bald_validate_elf::properties::CRASHPAD,
                7,
                2
            )
            | (b".data" | b".data.rel.ro", 1, 3)
            | (b".bss", 8, 3)
    )
}

/// Enumerate the admissible slot sizes using wide integers. Require the
/// smallest power of two or intervening half step that covers all headroom.
pub fn reserved_size(size: u64) -> Result<u64, Error> {
    if size == 0 {
        return Ok(0);
    }
    let need = u128::from(size) * 3 / 2 + 48;
    (5..64)
        .flat_map(|power| [1u64 << power, 3u64 << (power - 1)])
        .find(|&capacity| u128::from(capacity) >= need)
        .ok_or_else(|| Error::Unsupported("unrepresentable text reservation".into()))
}

/// Physical slots from a previously verified link. Keep the current
/// semantic order, file identities and contribution counts everywhere else.
#[derive(Default)]
pub struct Prior {
    pub order: Vec<usize>, // initial to current index, or empty for identity
    pub text: BTreeMap<Input, u64>,
    /// Original bytes of a relocation-free writable slot that grew.
    pub data: Option<(Input, Box<[u8]>)>,
}

fn definitions<'a>(obj: &Elf<'a>) -> Vec<&'a [u8]> {
    let mut names: Vec<_> =
        obj.symbols.iter().filter(|s| s.bind == 1 && s.section != 0 && !s.name.is_empty()).map(|s| s.name).collect();
    names.sort_unstable();
    names
}

impl Prior {
    /// A new reference can extract the same archive members in a different
    /// order. Match only uniquely identified sets of strong definitions. This
    /// order describes physical slots; binding, GC, references and symbol checks
    /// all keep the newly selected input indices.
    pub fn from_captures(
        old: &[&[u8]],
        current: &[&[u8]],
        objects: &[Elf<'_>],
        gc_sections: bool,
    ) -> Result<Self, ReadError> {
        if old.len() != objects.len() || objects.len() != current.len() {
            return Err(Unsupported("different object count in initial link".into()));
        }
        if gc_sections {
            return Ok(Self::default());
        }
        let mut remaining = BTreeMap::new();
        let mut order: Vec<_> = (0..objects.len()).collect();
        for (i, obj) in objects.iter().enumerate() {
            if current[i] == old[i] {
                continue;
            }
            let names = definitions(obj);
            if names.is_empty() || remaining.insert(names, i).is_some() {
                return Err(Unsupported("ambiguous changed object identities".into()));
            }
        }
        for (i, &bytes) in old.iter().enumerate() {
            if current[i] == bytes {
                continue;
            }
            let names = definitions(&parse(bytes)?);
            order[i] = remaining.remove(&names).ok_or_else(|| Unsupported("changed object definition set".into()))?;
        }
        if order.iter().copied().eq(0..objects.len()) {
            order.clear()
        }
        Ok(Self { order, ..Self::default() })
    }
}

pub type Entries = Vec<(u64, bald_validate_history::forward::Identity)>;

/// For whole-object replacement, the code slots can have a different
/// cardinality from the currently required functions. The only purpose of
/// the old slots is to establish the extent and permissible destinations.
#[derive(Default)]
pub struct Released {
    pub cold: Vec<(u64, u64)>, // (size, alignment) in cold contribution order
    pub live: Vec<usize>,
    pub addresses: Vec<(u64, u64)>,
    /// Offsets and unambiguous function names within each cold slot.
    pub functions: BTreeMap<usize, Entries>,
}

#[derive(Default)]
pub struct Layout {
    sizes: BTreeMap<&'static [u8], u64>,
    gnu: bool,
    relro_start: u64,
    bss_prefix: u64,
    // Group live contributions by output family, script class and
    // originating object. The first member can carry extra alignment.
    groups: BTreeMap<(&'static [u8], usize, usize), Vec<usize>>,
    offsets: BTreeMap<Input, (&'static [u8], u64)>,
}

impl Layout {
    /// Derive placement in input order within each GNU script class.
    /// Keep original input identities even when a class moves ahead of .text.
    pub fn from_inputs(
        mut inputs: Vec<(Input, &Section<'_>, bool)>,
        bss_prefix: u64,
        gnu: bool,
        lld: bool,
        gc: bool,
        reserved: bool,
    ) -> Result<Self, Error> {
        let mut layout = Self { gnu, bss_prefix, ..Self::default() };
        if bss_prefix != 0 {
            layout.sizes.insert(b".bss", bss_prefix);
        }
        let class = |name: &[u8]| {
            if gnu || lld {
                if let Some(rank) = special_text_rank(name) {
                    return (rank, Some(b".text".as_slice()));
                }
                if gnu && name.starts_with(b".gnu.linkonce.t.") {
                    return (4, Some(b".text".as_slice()));
                }
                if member(name, b".data.rel") && !member(name, b".data.rel.ro") {
                    return (4, Some(b".data".as_slice()));
                }
            }
            (4, family(name))
        };
        if gnu {
            inputs.sort_by_key(|(_, s, _)| class(s.name).0);
        }
        for (id, s, dead) in inputs {
            let (rank, name) = class(s.name);
            let name = name.unwrap_or_default();
            if !ordinary(&Section { flags: s.flags & !0x200, ..*s }, gc, name) || !s.align.max(1).is_power_of_two() {
                return Err(Error::Unsupported(format!("input section {id:?} {:?}", String::from_utf8_lossy(s.name))));
            }
            if !dead {
                if (gnu && gc || lld)
                    && !reserved
                    && (matches!(name, b".text" | b".data" | b".rodata")
                        || lld && matches!(name, b".data.rel.ro" | b".gcc_except_table")
                        || name == b".bss" && (lld || bss_prefix == 0))
                {
                    // LLD preserves file order across all text suffixes.
                    let class = if gnu { rank } else { 4 };
                    layout.groups.entry((name, class, id.0)).or_default().push(id.1);
                }
                layout.add(id, s, name, reserved)?;
            }
        }
        Ok(layout)
    }

    fn add(&mut self, id: Input, s: &Section<'_>, name: &'static [u8], reserved: bool) -> Result<(), Error> {
        let align = s.align.max(1);
        let end = self.sizes.entry(name).or_default();
        if name == b".debug_gdb_scripts" && *end != 0 {
            return Err(Error::Unsupported("multiple live debugger-script references".into()));
        }
        let start =
            end.checked_next_multiple_of(align).ok_or_else(|| Error::Unsupported("alignment overflow".into()))?;
        // CRT fragments fall through into one another. Only support
        // concatenation with no unverified executable padding between them.
        if matches!(name, b".init" | b".fini") && start != *end {
            return Err(Error::Unsupported("padding between startup code fragments".into()));
        }
        let extent = if reserved && name == b".text" { reserved_size(s.size)? } else { s.size };
        *end = start.checked_add(extent).ok_or_else(|| Error::Unsupported("section extent overflow".into()))?;
        self.offsets.insert(id, (name, start));
        Ok(())
    }

    /// An LLD or collected GNU client may align a file's contribution to its
    /// strongest live member, even if the first section needs less. The
    /// only alternative is minimum alignment. Check the entire intervening
    /// interval and preserve member order. Symbols and relocations must
    /// subsequently match the chosen placement, as for all other inputs.
    pub fn aligned(self, objects: &[Elf<'_>], image: &Elf<'_>) -> Result<Self, Error> {
        self.aligned_with_growth(objects, image, &BTreeMap::new())
    }

    /// For an edited, collected file, recover the original address of
    /// every released slot using its checked prior length. The replacement
    /// checker must account for the entire current contribution separately.
    pub fn aligned_with_growth(
        self,
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        grown: &BTreeMap<Input, &[u8]>,
    ) -> Result<Self, Error> {
        self.aligned_for_edits(objects, image, grown, &Prior::default(), &mut BTreeMap::new(), false)
    }

    pub fn aligned_for_edits(
        mut self,
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        grown: &BTreeMap<Input, &[u8]>,
        prior: &Prior,
        text: &mut BTreeMap<usize, Released>,
        plugin: bool,
    ) -> Result<Self, Error> {
        // Shared LLD links use the same input-file alignment as clients.
        let shared_lld = image.kind == 3 && !self.gnu && !self.groups.is_empty();
        if !plugin && !shared_lld && text.is_empty() && !bald_validate_elf::dynamic::is_client(image) {
            return Ok(self);
        }
        // An uncollected DSO with matching origins retains input
        // order. Rebuild only the ordinary text groups for its old slots.
        if !text.is_empty() && self.groups.is_empty() && self.gnu {
            for (&(file, section), &(name, _)) in &self.offsets {
                if name == b".text" {
                    if family(objects[file].sections[section].name) != Some(name) {
                        return Err(Error::Unsupported("special text class in edited provider".into()));
                    }
                    self.groups.entry((name, 4, file)).or_default().push(section);
                }
            }
        }
        // For NOBITS prefer ordinary layout if its extent fits. Otherwise
        // align the block after COMMON and every file to its strongest
        // member. locate() checks the extent including GNU word rounding.
        let chunked_bss = self.chunked_bss(objects, image)?;
        let extents = self.sizes.clone();
        let mut current = &[][..];
        let mut cursor = 0u64;
        for ((name, rank, file), members) in std::mem::take(&mut self.groups) {
            if current != name {
                current = name;
                cursor = if name == b".bss" && self.bss_prefix != 0 {
                    self.block_start(objects, name, self.bss_prefix)?
                } else {
                    0
                };
            }
            let input = &objects[file].sections;
            let Some(out) = image.sections.iter().find(|s| s.name == name) else {
                continue; // locate() rejects a missing nonempty output.
            };
            let base = if name == b".data.rel.ro" { self.relro_start } else { 0 };
            let minimal =
                if name == b".bss" { !chunked_bss } else { out.size.checked_sub(base) == Some(extents[name]) };
            if name == b".bss" && minimal {
                continue;
            }
            let mut released = text.get_mut(&file).filter(|_| name == b".text");
            let mut slots = Vec::new();
            if let Some(group) = &mut released {
                if rank != 4 || !group.live.is_empty() || group.cold.is_empty() {
                    return Err(Error::Unsupported("expected one ordinary edited text group".into()));
                }
                for i in members {
                    self.offsets.remove(&(file, i));
                    if input[i].size != 0 {
                        group.live.push(i);
                    }
                }
                slots.extend(group.cold.iter().enumerate().map(|(i, &(size, align))| (i, size, align)));
            } else {
                for i in members {
                    let size = grown.get(&(file, i)).map_or(input[i].size, |s| s.len() as u64);
                    // A sibling object may still occupy its original code slots.
                    let size = prior.text.get(&(file, i)).copied().unwrap_or(size);
                    slots.push((i, size, input[i].align.max(1)));
                }
            }
            let strongest = slots.iter().map(|slot| slot.2).max().unwrap_or(1);
            for (position, (i, size, natural)) in slots.into_iter().enumerate() {
                if !natural.is_power_of_two() {
                    return Err(Error::Unsupported("invalid prior slot alignment".into()));
                }
                // Only a file/class boundary may use the stronger value.
                let first = if position == 0 && (self.gnu || !minimal) { strongest } else { natural };
                let start = [first, natural]
                    .into_iter()
                    .filter_map(|align| cursor.checked_next_multiple_of(align))
                    .find(|&end| {
                        if name == b".bss" {
                            return true;
                        }
                        let Some(data) = out.data.get(base as usize..) else { return false };
                        let Some(bytes) = data.get(cursor as usize..end as usize) else { return false };
                        if name == b".text" { code_alignment_padding(bytes) } else { bytes.iter().all(|&b| b == 0) }
                    })
                    .ok_or_else(|| {
                        Error::Contradiction(format!("invalid alignment padding before input {file}, section {i}"))
                    })?;
                cursor =
                    start.checked_add(size).ok_or_else(|| Error::Contradiction("section extent overflow".into()))?;
                if let Some(group) = &mut released {
                    let address = out
                        .addr
                        .checked_add(start)
                        .ok_or_else(|| Error::Contradiction("text offset overflow".into()))?;
                    group.addresses.push((address, size));
                } else {
                    self.offsets.insert((file, i), (name, start));
                }
            }
            self.sizes.insert(name, cursor);
        }
        if text.values().any(|slots| slots.live.is_empty() || slots.addresses.len() != slots.cold.len()) {
            return Err(Error::Unsupported("missing collected text group".into()));
        }
        Ok(self)
    }

    /// The extent of `name` with every file's contributions placed as one
    /// block at its strongest alignment, after any COMMON prefix.
    /// Each member's offset when every file's contributions to `name` form
    /// one block at their strongest alignment, and the extent.
    fn grouped(&self, objects: &[Elf<'_>], name: &[u8]) -> Result<(BTreeMap<Input, u64>, u64), Error> {
        let overflow = || Error::Contradiction("section extent overflow".into());
        let mut offsets = BTreeMap::new();
        let mut cursor =
            if name == b".bss" && self.bss_prefix != 0 { self.block_start(objects, name, self.bss_prefix)? } else { 0 };
        for ((_, _, file), members) in self.groups.iter().filter(|((group, ..), _)| *group == name) {
            let input = &objects[*file].sections;
            let strongest = members.iter().map(|&i| input[i].align.max(1)).max().unwrap_or(1);
            for (position, &i) in members.iter().enumerate() {
                let align = if position == 0 { strongest } else { input[i].align.max(1) };
                cursor = cursor.checked_next_multiple_of(align).ok_or_else(overflow)?;
                offsets.insert((*file, i), cursor);
                cursor = cursor.checked_add(input[i].size).ok_or_else(overflow)?;
            }
        }
        Ok((offsets, cursor))
    }

    /// Whether `.bss` holds each file's contributions as one block. NOBITS
    /// has no padding to tell that from ordinary placement when both extents
    /// fit. Bald's serial binning (small links) places each section as GNU
    /// ld does, its parallel binning each file's block at the block's
    /// strongest alignment (bald_layout_bin_core), in either mode: in GNU
    /// mode the final word rounding can absorb a block's gap (bald-elf's own
    /// .bss), and in LLD mode a gap can move (Clang debug's ordinary .bss put
    /// one in front of a 32-byte-aligned COMDAT section and came to the same
    /// extent). A symbol of the first member the two place apart decides;
    /// without one, LLD mode takes the blocks. Every symbol and relocation is
    /// then checked against the choice.
    fn chunked_bss(&self, objects: &[Elf<'_>], image: &Elf<'_>) -> Result<bool, Error> {
        let Some((index, out)) = image.sections.iter().enumerate().find(|(_, s)| s.name == b".bss") else {
            return Ok(false);
        };
        let fits = |extent: u64| {
            if self.gnu {
                out.addr.checked_add(extent).and_then(|v| v.checked_next_multiple_of(8))
                    == out.addr.checked_add(out.size)
            } else {
                out.size == extent
            }
        };
        let (grouped, extent) = self.grouped(objects, b".bss")?;
        if !fits(self.sizes.get(&b".bss"[..]).copied().unwrap_or(0)) {
            return Ok(true);
        }
        if !fits(extent) {
            return Ok(false);
        }
        for (&(file, member), &chunked) in &grouped {
            let Some(&(_, ordinary)) = self.offsets.get(&(file, member)).filter(|(_, at)| *at != chunked) else {
                continue;
            };
            let defined = objects[file].symbols.iter().filter(|s| s.section == member && s.kind != 3 && s.kind != 4);
            for symbol in defined.filter(|s| !s.name.is_empty()) {
                let placed = |start: u64| {
                    let address = out.addr.checked_add(start).and_then(|a| a.checked_add(symbol.value));
                    image
                        .symbols
                        .iter()
                        .any(|s| s.name == symbol.name && s.section == index && Some(s.value) == address)
                };
                match (placed(ordinary), placed(chunked)) {
                    (true, false) => return Ok(false),
                    (false, true) => return Ok(true),
                    _ => {}
                }
            }
        }
        Ok(!self.gnu)
    }

    pub fn live(&self) -> impl Iterator<Item = (Input, &'static [u8])> + '_ {
        self.offsets.iter().map(|(&id, &(name, _))| (id, name))
    }

    /// COPY storage precedes the ordinary RELRO block. Inspect alignment
    /// gaps in that block only. share() adds the same base to final offsets.
    pub fn with_relro_prefix(mut self, objects: &[Elf<'_>], prefix: u64) -> Result<Self, Error> {
        self.relro_start = self.block_start(objects, b".data.rel.ro", prefix)?;
        Ok(self)
    }

    fn block_start(&self, objects: &[Elf<'_>], name: &[u8], prefix: u64) -> Result<u64, Error> {
        let align = self
            .offsets
            .iter()
            .filter(|(_, (family, _))| *family == name)
            .map(|(&(file, idx), _)| objects[file].sections[idx].align.max(1))
            .max()
            .unwrap_or(1);
        prefix
            .checked_next_multiple_of(align)
            .ok_or_else(|| Error::Contradiction("shared section alignment overflow".into()))
    }

    /// Return the offset of the aligned ordinary block within shared storage.
    pub fn share(&mut self, objects: &[Elf<'_>], name: &'static [u8], prefix: u64, total: u64) -> Result<u64, Error> {
        if !matches!(name, b".bss" | b".data.rel.ro") || prefix > total {
            return Err(Error::Contradiction("invalid shared section extent".into()));
        }
        let size = self.sizes.insert(name, total).unwrap_or_default();
        let start = self.block_start(objects, name, prefix)?;
        if start > total || size > total - start {
            return Err(Error::Contradiction("ordinary data outside shared section".into()));
        }
        for (family, offset) in self.offsets.values_mut() {
            if *family == name {
                *offset += start;
            }
        }
        Ok(start)
    }

    /// Size derived from ordinary inputs before any generated veneers.
    pub fn text_size(&self) -> u64 {
        self.sizes.get(b".text".as_slice()).copied().unwrap_or_default()
    }

    pub fn bss_size(&self) -> u64 {
        self.sizes.get(b".bss".as_slice()).copied().unwrap_or_default()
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
            if s.flags & 2 == 0 && s.name != b".note.stapsdt" {
                continue;
            }
            if matches!(s.name, b".eh_frame" | b".eh_frame_hdr" | b".note.gnu.property" | b".note.gnu.build-id")
                || generated(s.name)
            {
                continue;
            }
            if !(ordinary(s, gc, s.name) || pooled_size.is_some() && s.name == b".rodata" && s.flags & 0x12 == 0x12) {
                return Err(Error::Contradiction(format!("unexpected allocated output section {idx}")));
            }
            let Some((&name, &size)) = self.sizes.get_key_value(s.name) else {
                if s.size == 0 {
                    continue;
                }
                return Err(Error::Contradiction(format!("unexplained output section {idx}")));
            };
            // The GNU script aligns the end of .bss to a machine word.
            let expected = if self.gnu && name == b".bss" {
                s.addr
                    .checked_add(size)
                    .and_then(|v| v.checked_next_multiple_of(8))
                    .map(|end| end - s.addr)
                    .ok_or_else(|| Error::Contradiction("BSS extent overflow".into()))?
            } else {
                size
            };
            if s.size != expected || sections.insert(name, idx).is_some() {
                return Err(Error::Contradiction(format!(
                    "duplicate or wrong extent for {:?}, expected {expected:#x} got {:#x}",
                    String::from_utf8_lossy(name),
                    s.size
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
