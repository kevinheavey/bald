//! Check merged ELF strings and fixed-width constants independently of the linker's packing choices.
#![forbid(unsafe_code)]

mod fixed;
pub mod prior;

use bald_validate_elf::{Elf, Rela, Section};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

impl From<bald_validate_pool::Error> for Error {
    fn from(error: bald_validate_pool::Error) -> Self {
        match error {
            bald_validate_pool::Error::Unsupported(s) => Self::Unsupported(s),
            bald_validate_pool::Error::Contradiction(s) => Self::Contradiction(s),
        }
    }
}

#[derive(Default, Debug)]
pub struct Pool {
    /// Size of output .rodata including the supplied ordinary prefix.
    pub output_size: u64,
    /// Number of live non-empty mergeable input sections checked.
    pub sections: usize,
    /// Input bytes, including terminators and every duplicate.
    pub bytes: u64,
    /// (Input file, section, offset) to (output section, virtual address).
    /// Non-contiguous pools cannot use a single section base for objects.
    pub symbols: BTreeMap<(usize, usize, u64), (usize, u64)>,
    pub separate: bool,
    // Checked current references to edited strings have no address
    // until the whole current contribution is independently located.
    targets: BTreeMap<(usize, usize, u64), Option<u64>>,
    alternatives: BTreeMap<(usize, usize, u64), u64>,
    awaiting: BTreeSet<SectionId>,
}

const SEPARATE: &[u8] = b"rodata.cst32";

impl Pool {
    /// Rebind checked uses of whole-section copies in a replacement image.
    /// The caller checks copy bytes, extents and ownership before supplying
    /// (output section, base address). Keep the original pool obligations
    /// and never revive a field whose source was discarded.
    pub fn redirect(&mut self, objects: &[Elf<'_>], copies: &BTreeMap<SectionId, (usize, u64)>) -> Result<(), Error> {
        if self.awaiting.iter().any(|id| !copies.contains_key(id)) {
            return Err(Error::Contradiction("edited strings lack a checked current placement".into()));
        }
        let mut files = BTreeSet::new();
        let mut pending = BTreeSet::new();
        for (&id @ (file, section), &(output, base)) in copies {
            let input = objects
                .get(file)
                .and_then(|o| o.sections.get(section))
                .filter(|s| is_merge(s) && s.size != 0)
                .ok_or_else(|| Error::Unsupported(format!("invalid merged copy source {id:?}")))?;
            if output == 0 || !base.is_multiple_of(input.align.max(1)) || base.checked_add(input.size).is_none() {
                return Err(Error::Contradiction(format!("invalid merged copy address {id:?}")));
            }
            files.insert(file);
            pending.insert(id);
        }
        for file in files {
            let obj = &objects[file];
            for s in &obj.symbols {
                let id = (file, s.section);
                if s.kind == 1
                    && let Some(&(output, base)) = copies.get(&id)
                {
                    let key = (file, s.section, s.value);
                    if !self.symbols.contains_key(&key) && !self.awaiting.contains(&id) {
                        return Err(Error::Unsupported(format!("unchecked merged copy symbol {id:?}")));
                    }
                    let addr = base
                        .checked_add(s.value)
                        .ok_or_else(|| Error::Contradiction("merged symbol overflow".into()))?;
                    self.symbols.insert(key, (output, addr));
                    pending.remove(&id);
                }
            }
            for r in &obj.relas {
                let Some(address) = self.targets.get_mut(&(file, r.section, r.offset)) else { continue };
                let s =
                    obj.symbols.get(r.symbol).ok_or_else(|| Error::Unsupported("missing merged copy symbol".into()))?;
                let id = (file, s.section);
                if let Some(&(_, base)) = copies.get(&id) {
                    // A contiguous copy uses the original S. The ordinary
                    // field checker applies A once, including for STT_SECTION.
                    *address = Some(
                        base.checked_add(s.value)
                            .ok_or_else(|| Error::Contradiction("merged copy target overflow".into()))?,
                    );
                    pending.remove(&id);
                }
            }
        }
        if let Some(id) = pending.first() {
            return Err(Error::Unsupported(format!("no checked use of merged copy {id:?}")));
        }
        self.awaiting.clear();
        Ok(())
    }

    /// This exact non-dot section is separate from the .rodata family.
    pub fn owns_separate(&self, name: &[u8]) -> bool {
        self.separate && name == SEPARATE
    }

    /// For an anonymous single-use constant, check membership in the
    /// independently proved set of exact copies. Never discover a copy
    /// by looking at a displacement. All other fields have one target.
    pub fn field(&self, file: usize, r: &Rela, base: u64, bytes: &[u8]) -> Option<u64> {
        let primary = self.resolve(file, r)?;
        if let Some(&other) = self.alternatives.get(&(file, r.section, r.offset))
            && let Some(expected) = other.checked_add_signed(r.addend)
            && let Some(place) = base.checked_add(r.offset)
            && let Ok(delta) = i32::try_from(i128::from(expected) - i128::from(place))
            && bytes.get(r.offset as usize..).is_some_and(|tail| tail.starts_with(&delta.to_le_bytes()))
        {
            return Some(other);
        }
        Some(primary)
    }

    /// Expected S in S + A or S + A - P for a field referring to the pool.
    pub fn resolve(&self, file: usize, r: &Rela) -> Option<u64> {
        self.targets.get(&(file, r.section, r.offset)).copied().flatten()
    }
}

pub fn is_merge(s: &Section<'_>) -> bool {
    // A single live rustc debugger-script string has its own output
    // section. Ordinary placement checks its bytes and sole ownership.
    s.flags & 0x12 == 0x12 && s.name != b".debug_gdb_scripts"
}

const RETAIN: u64 = 0x20_0000;

fn flags(s: &Section<'_>, gc: bool) -> u64 {
    if gc { s.flags & !RETAIN } else { s.flags }
}

type SectionId = (usize, usize);

#[derive(Default)]
struct Strings<'a> {
    // Preserve each original atom's identity, including repeated objects.
    atoms: BTreeMap<SectionId, BTreeMap<u64, &'a [u8]>>,
    counts: BTreeMap<&'a [u8], usize>,
    alignment: Option<u64>,
    aligned_empty: BTreeSet<&'a [u8]>,
    mixed: bool,
    copies: bald_validate_pool::Copies<'a>,
}

impl<'a> Strings<'a> {
    fn add(&mut self, id: SectionId, s: &Section<'a>, live: bool, gc: bool) -> Result<(), Error> {
        let align = s.align.max(1);
        let width = s.entsize;
        if !(s.name == b".rodata" || s.name.starts_with(b".rodata."))
            || s.kind != 1
            || (s.link, s.info) != (0, 0)
            || flags(s, gc) != 0x32
            || !align.is_power_of_two()
            || !matches!(width, 1 | 4)
            || align < width
            || !s.size.is_multiple_of(width)
            || s.data.len() as u64 != s.size
            || s.size > 0 && !s.data.ends_with(&[0; 4][..width as usize])
        {
            return Err(Error::Unsupported(format!("input {id:?}: expected NUL-terminated strings in .rodata")));
        }
        if !live || s.size == 0 {
            return Ok(());
        }
        let required = self.alignment.get_or_insert(align);
        self.mixed |= *required != align || width != 1;
        *required = (*required).max(align);
        let mut start = 0u64;
        let atoms = self.atoms.entry(id).or_default();
        for (i, c) in s.data.chunks_exact(width as usize).enumerate() {
            if c.iter().any(|&b| b != 0) {
                continue;
            }
            let end = (i + 1) * width as usize;
            let atom = &s.data[start as usize..end];
            let aligned = start.is_multiple_of(align);
            self.copies.record_string(atom, align, id, start);
            if atom.len() == width as usize {
                if aligned {
                    self.aligned_empty.insert(atom);
                }
            } else if !aligned {
                return Err(Error::Unsupported(format!("input {id:?}: unaligned string at {start:#x}")));
            }
            atoms.insert(start, atom);
            *self.counts.entry(atom).or_default() += 1;
            start += atom.len() as u64;
        }
        Ok(())
    }

    // Consume every byte after the independently checked plain contributions.
    // The only bytes outside known atoms are zeroes up to the next alignment.
    fn placements(
        &mut self,
        out: &Section<'_>,
        plain: u64,
        constants: &mut fixed::Fixed<'a>,
        gc: bool,
        collect: impl FnOnce(&fixed::Fixed<'a>, &mut bald_validate_pool::Copies<'a>) -> Result<(), Error>,
    ) -> Result<BTreeMap<&'a [u8], u64>, Error> {
        let align = self.alignment.unwrap_or(1);
        let format = match (flags(out, gc), out.entsize) {
            (2, 0) => true,
            (0x32, 1) => plain == 0 && constants.atoms.is_empty(),
            (0x12, width) => plain == 0 && self.atoms.is_empty() && constants.uniform(width),
            _ => false,
        };
        if out.kind != 1
            || (out.link, out.info) != (0, 0)
            || !format
            || out.align.max(1) < align
            || !out.align.max(1).is_power_of_two()
            || !out.addr.is_multiple_of(out.align.max(1))
            || out.data.len() as u64 != out.size
            || out.addr.checked_add(out.size).is_none()
            || plain >= out.size
        {
            return Err(Error::Contradiction("wrong .rodata string pool metadata or extent".into()));
        }
        // Even naturally aligned constants can occur inside longer strings
        // or alignment fill. Require a disjoint witness for every atom in
        // that case, before resolving a single outbound displacement.
        let ranges = if self.mixed { None } else { constants.ranges(out, plain)? };
        let Some(mut ranges) = ranges else {
            if !self.mixed && self.atoms.is_empty() {
                return Err(Error::Unsupported("ambiguous or overlapping constant locations".into()));
            }
            if is_merge(out) {
                return Err(Error::Unsupported("mixed strings with output entity size".into()));
            }
            self.mixed = true;
            self.copies.drop_padding(&self.aligned_empty);
            collect(constants, &mut self.copies)?;
            self.copies.check(out, plain)?;
            return Ok(BTreeMap::new());
        };
        let mut possible_empty = false;
        let mut whole = BTreeMap::new();
        let mut cursor = plain;
        while cursor < out.size {
            let mut limit = out.size;
            if let Some((&at, &width)) = ranges.first_key_value() {
                // A run ending in a constant can start on that constant's
                // alignment even when its first atoms are strings. Accept
                // only the minimum zero fill and never use it as an address.
                if let Some(start) = cursor.checked_next_multiple_of(width)
                    && start <= at
                    && (start == at || out.data[start as usize] != 0)
                    && out.data[cursor as usize..start as usize].iter().all(|&b| b == 0)
                {
                    possible_empty |= cursor.checked_next_multiple_of(align).is_some_and(|n| n < start);
                    if start == at {
                        ranges.pop_first();
                        cursor = at + width;
                        continue;
                    }
                    cursor = start;
                }
                limit = at;
            }
            let start = cursor
                .checked_next_multiple_of(align)
                .filter(|&n| n < limit)
                .ok_or_else(|| Error::Contradiction("trailing string pool padding".into()))?;
            if out.data[cursor as usize..start as usize].iter().any(|&b| b != 0) {
                return Err(Error::Contradiction(format!("nonzero string pool padding at {cursor:#x}")));
            }
            let tail = &out.data[start as usize..limit as usize];
            let end = tail
                .iter()
                .position(|&b| b == 0)
                .ok_or_else(|| Error::Contradiction(format!("unterminated output string at {start:#x}")))?;
            let Some((&atom, &count)) = self.counts.get_key_value(&tail[..=end]) else {
                return Err(Error::Contradiction(format!("unexplained output string at {start:#x}")));
            };
            if whole.insert(atom, out.addr + start).is_some() {
                let reason = format!("repeated output string at {start:#x}");
                return Err(if count > 1 { Error::Unsupported(reason) } else { Error::Contradiction(reason) });
            }
            cursor = start + atom.len() as u64;
        }

        if possible_empty && !self.aligned_empty.is_empty() && !whole.contains_key([0].as_slice()) {
            return Err(Error::Unsupported("ambiguous empty string in alignment padding".into()));
        }

        // A standalone occurrence accounts for the complete string. Otherwise
        // require one unambiguous aligned suffix, including the terminating NUL.
        // Never consult the relocated fields to choose a destination.
        let mut placements = whole.clone();
        for &atom in self.counts.keys() {
            if whole.contains_key(atom) {
                continue;
            }
            // Zeroes inside an alignment gap may be coalesced as an
            // empty string or omitted. An address into omitted padding is
            // never a witness for an input reference.
            if atom == [0] && self.aligned_empty.is_empty() {
                continue;
            }
            let mut candidates = whole.iter().filter_map(|(host, &base)| {
                let prefix = host.strip_suffix(atom)?;
                (prefix.len() as u64).is_multiple_of(align).then_some(base + prefix.len() as u64)
            });
            let Some(addr) = candidates.next() else {
                return Err(Error::Contradiction(format!("missing aligned {}-byte string", atom.len())));
            };
            if candidates.next().is_some() {
                return Err(Error::Unsupported(format!("ambiguous suffix at {addr:#x}")));
            }
            placements.insert(atom, addr);
        }
        Ok(placements)
    }
}

// Clang may embed a PC-relative string table in ordinary .rodata. A
// RIP-relative LEA from live code must name its base and the first row
// must target a mergeable string. Neither witness reads the output.
fn embedded_tables(obj: &Elf<'_>, file: usize, dead: &BTreeSet<SectionId>) -> BTreeSet<(usize, u64)> {
    let mut bases = BTreeSet::new();
    for r in &obj.relas {
        if r.kind != 2 {
            continue;
        }
        let s = obj.symbols[r.symbol];
        let source = &obj.sections[r.section];
        if s.kind == 3
            && s.value == 0
            && source.flags & 4 != 0
            && obj.sections.get(s.section).is_some_and(|s| s.name == b".rodata" && s.flags == 2)
            && !dead.contains(&(file, r.section))
            && matches!(source.data.get(..r.offset as usize), Some([..,0x48..=0x4f,0x8d,modrm]) if modrm & 0xc7 == 5)
            && let Some(base) = 4u64.checked_add_signed(r.addend)
        {
            bases.insert((s.section, base));
        }
    }
    if bases.is_empty() {
        return bases;
    }
    obj.relas
        .iter()
        .filter(|r| {
            r.kind == 2
                && bases.contains(&(r.section, r.offset))
                && obj.sections.get(obj.symbols[r.symbol].section).is_some_and(|s| is_merge(s) && s.flags & 32 != 0)
        })
        .map(|r| (r.section, r.offset))
        .collect()
}

// A section symbol's addend selects a byte *before* pooling. A local
// label already selects the byte, and its addend applies *after* pooling.
fn target(
    atoms: &BTreeMap<u64, &[u8]>,
    address: impl FnOnce(&[u8]) -> Result<Option<u64>, Error>,
    symbol: bald_validate_elf::Symbol<'_>,
    r: &Rela,
    source: &Section<'_>,
    tables: &BTreeSet<(usize, u64)>,
) -> Result<Option<u64>, Error> {
    let code = source.flags & 4 != 0;
    let section = symbol.kind == 3;
    let offset = if section {
        u64::try_from(r.addend).map_err(|_| Error::Unsupported("negative pooled section offset".into()))?
    } else {
        symbol.value
    };
    let Some((&start, &atom)) =
        atoms.range(..=offset).next_back().filter(|(start, atom)| offset - **start < atom.len() as u64)
    else {
        return Err(Error::Unsupported(format!("string reference outside input at {offset:#x}")));
    };
    let addr = address(atom)?.map(|base| base + (offset - start));
    if section {
        if code && matches!(r.kind, 2 | 24) {
            // A RIP-relative MOV can load a subword of a constant via
            // a section symbol. Require both A and A + 4 to land in
            // that same atom, so the PC bias cannot select a neighbour.
            let prefix = source.data.get(..r.offset as usize);
            if r.kind != 2
                || offset - start + 4 >= atom.len() as u64
                || !matches!(prefix,Some([..,0x8b,modrm]) if modrm & 0xc7 == 5)
            {
                return Err(Error::Unsupported("ambiguous PC bias on pooled section symbol".into()));
            }
        }
        // The ordinary field decoder subtracts A to recover S.
        return Ok(addr.map(|a| a.wrapping_sub(offset)));
    }
    let addend = match (r.kind, code) {
        // SHUFPD has a one-byte lane selector after the disp32.
        // Require the RIP-relative ModRM and an actual trailing byte.
        (2, true)
            if r.offset.checked_add(4).is_some_and(|end| end < source.data.len() as u64)
                && matches!(source.data[..r.offset as usize], [..,0x66,0x0f,0xc6,modrm] | [..,0x66,0x40..=0x4f,0x0f,0xc6,modrm] if modrm & 0xc7 ==5) =>
        {
            i128::from(r.addend) + 5
        }
        (2, true) => i128::from(r.addend) + 4, // RIP immediately after disp32
        // LLVM's PC-relative switch table stores S - base. The row
        // offset in A cancels the offset in P, without indexing S.
        (2, false)
            if source.flags == 2
                && source.kind == 1
                && r.offset.is_multiple_of(4)
                && let Ok(row) = u64::try_from(r.addend)
                && row.is_multiple_of(4)
                && let Some(base) = r.offset.checked_sub(row)
                && (base == 0 && source.name.starts_with(b".rodata..Lswitch.table.")
                    || tables.contains(&(r.section, base))) =>
        {
            0
        }
        (1 | 10 | 11, _) | (2 | 24, false) => i128::from(r.addend),
        _ => return Err(Error::Unsupported("relocation type on local string label".into())),
    };
    if !(0..atom.len() as i128).contains(&(i128::from(offset - start) + addend)) {
        return Err(Error::Unsupported("addend crosses a pooled string boundary".into()));
    }
    Ok(addr)
}

/// Check a tail pool following `plain_rodata_size` ordinary bytes. Dead
/// sections contribute no storage and cannot justify a live reference.
pub fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    dead: &BTreeSet<(usize, usize)>,
    plain_rodata_size: u64,
    gc: bool,
) -> Result<Pool, Error> {
    check_pool(objects, image, dead, plain_rodata_size, gc, &BTreeMap::new())
}

/// Recover original pooled addresses before rebinding whole-section copies.
/// Retired bytes may only come from the corresponding mergeable input section
/// in a verified initial link. The caller must redirect every such section
/// to an independently checked live copy before using this pool.
pub fn check_pool(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    dead: &BTreeSet<(usize, usize)>,
    plain_rodata_size: u64,
    gc: bool,
    retired: &BTreeMap<SectionId, &[u8]>,
) -> Result<Pool, Error> {
    let mut pool = Pool { output_size: plain_rodata_size, ..Pool::default() };
    let mut strings = Strings::default();
    let mut edited = Strings::default();
    let mut constants = fixed::Fixed::default();
    let mut separate = fixed::Fixed::default();
    for (file, obj) in objects.iter().enumerate() {
        for (index, s) in obj.sections.iter().enumerate().filter(|(_, s)| is_merge(s)) {
            let id = (file, index);
            if s.flags & 0x20 != 0 {
                let live = !dead.contains(&id);
                if let Some(&data) = retired.get(&id) {
                    if !live || s.size == 0 || data.is_empty() {
                        return Err(Error::Unsupported("edited empty or dead string section".into()));
                    }
                    strings.add(id, &Section { data, size: data.len() as u64, ..*s }, live, gc)?;
                    edited.add(id, s, live, gc)?;
                    pool.awaiting.insert(id);
                } else {
                    strings.add(id, s, live, gc)?;
                }
            } else if s.name == SEPARATE {
                separate.add(id, s, !dead.contains(&id), gc)?;
            } else {
                let data = retired.get(&id).copied().unwrap_or(s.data);
                constants.add(id, &Section { data, ..*s }, !dead.contains(&id), gc)?;
                strings.mixed |= s.size > 0 && !dead.contains(&id) && s.align != s.entsize;
            }
        }
        for s in &obj.symbols {
            if obj.sections.get(s.section).is_some_and(is_merge)
                && !(s.kind == 1
                    && s.size != 0
                    && !s.name.is_empty()
                    && (s.bind == 0 && s.vis == 0 || s.bind == 1 && matches!(s.vis, 0 | 2)))
                && !(s.bind == 0
                    && s.size == 0
                    && s.vis == 0
                    && (s.kind == 3 && s.value == 0 || s.kind == 0 && s.name.starts_with(b".L")))
            {
                return Err(Error::Unsupported(format!("input {file}: symbol in pooled section {}", s.section)));
            }
        }
        for r in &obj.relas {
            if r.section >= obj.sections.len() || r.symbol >= obj.symbols.len() {
                return Err(Error::Unsupported(format!("input {file}: relocation index outside table")));
            }
            if is_merge(&obj.sections[r.section]) {
                return Err(Error::Unsupported(format!("input {file}: relocated string contents")));
            }
        }
    }

    let mut placements = BTreeMap::new();
    let mut primary = None;
    let secondary = separate.check_separate(image, gc)?;
    pool.separate = secondary.is_some();
    if strings.alignment.is_some() || !constants.atoms.is_empty() {
        let mut outputs = image.sections.iter().enumerate().filter(|(_, s)| s.name == b".rodata" && s.flags & 2 != 0);
        let (index, out) = outputs.next().ok_or_else(|| Error::Contradiction("missing .rodata string pool".into()))?;
        if outputs.next().is_some() {
            return Err(Error::Contradiction("duplicate .rodata output".into()));
        }
        placements = strings.placements(out, plain_rodata_size, &mut constants, gc, |constants, copies| {
            constants.collect_constants(copies, objects, image, index)
        })?;
        pool.output_size = out.size;
        primary = Some(index);
    }
    // Coverage and references describe the current inputs. The retired
    // layout above accounts only for bytes in the original pool.
    strings.atoms.extend(edited.atoms);
    for atoms in strings.atoms.values().chain(constants.atoms.values()).chain(separate.atoms.values()) {
        pool.sections += 1;
        for atom in atoms.values() {
            pool.bytes = pool
                .bytes
                .checked_add(atom.len() as u64)
                .ok_or_else(|| Error::Unsupported("string byte count overflow".into()))?;
        }
    }
    let locate = |file, section| {
        let id = &(file, section);
        if let Some(atoms) = strings.atoms.get(id) {
            return Some((primary?, atoms, &placements));
        }
        if let Some(atoms) = constants.atoms.get(id) {
            return Some((primary?, atoms, &constants.locations));
        }
        Some((secondary?, separate.atoms.get(id)?, &separate.locations))
    };
    let address = |file, section, atom: &[u8]| {
        let (_, _, locations) = locate(file, section)?;
        let s = objects[file].sections[section];
        if s.name != SEPARATE && strings.mixed {
            if s.flags & 32 != 0 && atom.iter().all(|&b| b == 0) && !strings.aligned_empty.contains(atom) {
                return None;
            }
            return strings.copies.address(atom, &s);
        }
        locations.get(atom).copied()
    };
    for (file, obj) in objects.iter().enumerate() {
        for s in &obj.symbols {
            if s.kind != 1 || !obj.sections.get(s.section).is_some_and(is_merge) || dead.contains(&(file, s.section)) {
                continue;
            }
            let Some((output, atoms, _)) = locate(file, s.section) else {
                return Err(Error::Unsupported("object in empty pooled section".into()));
            };
            let atom = atoms
                .get(&s.value)
                .filter(|atom| s.size <= atom.len() as u64)
                .ok_or_else(|| Error::Unsupported("object outside one pooled atom".into()))?;
            if pool.awaiting.contains(&(file, s.section)) {
                continue;
            }
            let address =
                address(file, s.section, atom).ok_or_else(|| Error::Unsupported("object in pooled padding".into()))?;
            pool.symbols.insert((file, s.section, s.value), (output, address));
        }
        let tables = embedded_tables(obj, file, dead);
        for r in &obj.relas {
            let s = obj.symbols[r.symbol];
            if dead.contains(&(file, r.section)) || !obj.sections.get(s.section).is_some_and(is_merge) {
                continue;
            }
            let (_, atoms, _) = locate(file, s.section)
                .ok_or_else(|| Error::Unsupported("live reference to dead or empty string section".into()))?;
            let addr = target(
                atoms,
                |atom| {
                    if pool.awaiting.contains(&(file, s.section)) {
                        Ok(None)
                    } else {
                        address(file, s.section, atom)
                            .map(Some)
                            .ok_or_else(|| Error::Unsupported("reference into string padding".into()))
                    }
                },
                s,
                r,
                &obj.sections[r.section],
                &tables,
            )?;
            let input = obj.sections[s.section];
            if strings.mixed
                && retired.is_empty()
                && (r.kind, r.addend) == (2, -4)
                && obj.sections[r.section].flags & 4 != 0
                && s.kind == 1
                && s.bind == 0
                && s.name.starts_with(b".L")
                && input.flags & 32 == 0
                && input.align == input.entsize
                && s.size == input.align
                && let Some(&atom) = atoms.get(&s.value)
                && let Some(other) = strings.copies.stronger_constant(atom, (file, s.section))
                && addr != Some(other)
                && obj.relas.iter().filter(|other| other.symbol == r.symbol).count() == 1
            {
                pool.alternatives.insert((file, r.section, r.offset), other);
            }
            if pool.targets.insert((file, r.section, r.offset), addr).is_some() {
                return Err(Error::Unsupported("overlapping string references".into()));
            }
        }
    }
    Ok(pool)
}
