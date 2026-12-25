//! Whether a patched image says what a fresh link's does, wherever each put
//! things: both are read through their own PDB, which tells what lies where,
//! and the relocations of the objects, which tell what refers to what.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::pdb::{Place, Places};

const AMD64: u16 = 0x8664;
const I386: u16 = 0x14c;
const ARM64: u16 = 0xaa64;

fn number(bytes: &[u8], at: usize, size: usize) -> Option<u64> {
    let bytes = bytes.get(at..at + size)?;
    Some(bytes.iter().rev().fold(0, |value, byte| value << 8 | u64::from(*byte)))
}

fn word(bytes: &[u8], at: usize) -> Option<u32> {
    number(bytes, at, 4).map(|value| value as u32)
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes.split(|b| *b == 0).next().unwrap_or_default()).into_owned()
}

struct Section {
    name: String,
    address: u32,
    size: u32,
    raw: usize,
    raw_size: u32,
}

/// An image, with what its addresses mean.
pub(crate) struct Image {
    path: PathBuf,
    data: Vec<u8>,
    machine: u16,
    wide: bool,
    base: u64,
    entry: u32,
    /// The data directories: address and size.
    directories: Vec<(u32, u32)>,
    sections: Vec<Section>,
    /// The import each slot of an import address table holds.
    slots: BTreeMap<u32, String>,
    places: Places,
}

impl Image {
    pub(crate) fn read(path: &Path, places: Places) -> Result<Image, String> {
        let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::parse(path, data, places).ok_or_else(|| format!("{}: a header or table is cut short", path.display()))
    }

    fn parse(path: &Path, data: Vec<u8>, places: Places) -> Option<Image> {
        let pe = word(&data, 0x3c)? as usize;
        let optional = pe + 24;
        let wide = number(&data, optional, 2)? == 0x20b;
        let directories = optional + if wide { 112 } else { 96 };
        let headers = optional + number(&data, pe + 20, 2)? as usize;
        let mut image = Image {
            path: path.to_owned(),
            machine: number(&data, pe + 4, 2)? as u16,
            wide,
            base: if wide { number(&data, optional + 24, 8)? } else { number(&data, optional + 28, 4)? },
            entry: word(&data, optional + 16)?,
            directories: (0..word(&data, directories - 4)? as usize)
                .map(|i| Some((word(&data, directories + i * 8)?, word(&data, directories + i * 8 + 4)?)))
                .collect::<Option<_>>()?,
            sections: (0..number(&data, pe + 6, 2)? as usize)
                .map(|i| {
                    let header = headers + i * 40;
                    Some(Section {
                        name: text(data.get(header..header + 8)?),
                        size: word(&data, header + 8)?,
                        address: word(&data, header + 12)?,
                        raw_size: word(&data, header + 16)?,
                        raw: word(&data, header + 20)? as usize,
                    })
                })
                .collect::<Option<_>>()?,
            data,
            slots: BTreeMap::new(),
            places,
        };
        image.slots = image.imports()?;
        Some(image)
    }

    fn directory(&self, index: usize) -> (u32, u32) {
        self.directories.get(index).copied().unwrap_or_default()
    }

    /// `size` bytes at `address`, zeros where the file has none.
    fn bytes(&self, address: u32, size: u32) -> Option<Vec<u8>> {
        let section = self.section(address)?;
        let start = address - section.address;
        let end = start.checked_add(size).filter(|end| *end <= section.size.max(section.raw_size))?;
        let held = |at: u32| section.raw + at.min(section.raw_size) as usize;
        let mut bytes = self.data.get(held(start)..held(end))?.to_vec();
        bytes.resize(size as usize, 0);
        Some(bytes)
    }

    fn section(&self, address: u32) -> Option<&Section> {
        self.sections.iter().find(|s| address >= s.address && address - s.address < s.size.max(s.raw_size))
    }

    fn word(&self, address: u32) -> Option<u32> {
        word(&self.bytes(address, 4)?, 0)
    }

    fn string(&self, address: u32) -> Option<String> {
        let section = self.section(address)?;
        let from = section.raw + (address - section.address) as usize;
        Some(text(self.data.get(from..section.raw + section.raw_size as usize)?))
    }

    /// The slots of the import and delay-load import tables.
    fn imports(&self) -> Option<BTreeMap<u32, String>> {
        let mut slots = BTreeMap::new();
        // The size of a table's row, and where in it the library's name, the
        // imports' names and the slots are.
        for (index, row, [library, names, first]) in [(1, 20, [12, 0, 16]), (13, 32, [4, 16, 12])] {
            let mut at = self.directory(index).0;
            while at != 0 && self.word(at + library)? != 0 {
                let library = self.string(self.word(at + library)?)?.to_lowercase();
                let (mut name, mut slot) = (self.word(at + names)?, self.word(at + first)?);
                let size = if self.wide { 8 } else { 4 };
                loop {
                    let entry = number(&self.bytes(name, size)?, 0, size as usize)?;
                    if entry == 0 {
                        break;
                    }
                    let import = if entry >> (size * 8 - 1) == 1 {
                        format!("#{}", entry & 0xffff)
                    } else {
                        self.string(entry as u32 + 2)?
                    };
                    slots.insert(slot, format!("the slot of {library}!{import}"));
                    (name, slot) = (name + size, slot + size);
                }
                at += row;
            }
        }
        Some(slots)
    }

    /// What is at `address`, in words that hold for any layout.
    fn label(&self, address: u32) -> String {
        if let Some(import) = self.slots.get(&address) {
            return import.clone();
        }
        // A function that a patch moved leaves a jump where it was, which
        // belongs to no object.
        let mut address = address;
        for _ in 0..8 {
            let Some(at) = self.sections.iter().rposition(|s| s.address <= address) else {
                return format!("the image + {address:#x}");
            };
            let offset = address - self.sections[at].address;
            // A patch's jump is the linker's own contribution, or was never one.
            let place = self.places.find(at as u32 + 1, offset);
            let left = place.is_none_or(|place| place.is_linker_code() && place.start == offset);
            match self.jump(address).filter(|_| left) {
                Some(to) => address = to,
                None => return self.places.label(at as u32 + 1, offset),
            }
        }
        "<a circle of jumps>".into()
    }

    /// Where a jump at `address` goes.
    fn jump(&self, address: u32) -> Option<u32> {
        if self.machine == ARM64 {
            let word = self.word(address)?;
            (word >> 26 == 5).then(|| address.wrapping_add_signed((word << 6).cast_signed() >> 4))
        } else {
            let bytes = self.bytes(address, 5)?;
            (bytes[0] == 0xe9).then(|| Some(address.wrapping_add(5).wrapping_add(word(&bytes, 1)?)))?
        }
    }

    /// What an absolute address in the image names.
    fn absolute(&self, value: u64) -> String {
        match value.checked_sub(self.base) {
            Some(address) if address < 1 << 31 => self.label(address as u32),
            _ => format!("the value {value:#x}"),
        }
    }

    /// The start of the section of the thread-local storage template.
    fn tls(&self) -> Option<u32> {
        let directory = self.bytes(self.directory(9).0, 8)?;
        let start = number(&directory, 0, if self.wide { 8 } else { 4 })?.checked_sub(self.base)?;
        Some(self.section(start as u32)?.address)
    }

    /// The bytes of `place` with what its relocations refer to named and
    /// masked, if it holds the section `from` of an object: elsewhere it has
    /// that section's bytes.
    fn contents(&self, place: &Place, from: &Input) -> Option<String> {
        let start = self.sections.get(place.section as usize - 1)?.address + place.start;
        let mut bytes = self.bytes(start, place.size)?;
        let mut own = from.data.clone()?;
        let mut sites = String::new();
        // The page each symbol's ADRP last gave.
        let mut pages = BTreeMap::new();
        let mut high = BTreeMap::new();
        for &(at, symbol, kind) in &from.relocations {
            let here = start + at;
            let (size, mask) = field(self.machine, kind)?;
            let at = at as usize;
            let value = number(&bytes, at, size)?;
            bytes[at..at + size].iter_mut().zip(mask.to_le_bytes()).for_each(|(byte, mask)| *byte &= !mask);
            let relative = |by: i64| Some(self.label(u32::try_from(i64::from(here) + by).ok()?));
            let signed = |bits: u32, low: u32| ((value << (64 - bits - low)) as i64) >> (64 - bits);
            // A switch's table holds `case - table`: the addend is also the
            // field's place in the table, and what is left names the code.
            let addend = match number(&own, at, size) {
                Some(addend) if !place.is_code() => i64::from((addend as u32).cast_signed()),
                _ => 0,
            };
            let secrel = |offset: u64| Some(self.label(self.tls()? + offset as u32));
            // An instruction's 12-bit immediate, and that of a load or store
            // in units of what it moves.
            let immediate = value >> 10 & 0xfff;
            let scale = value >> 30 | if value & 0x0480_0000 == 0x0480_0000 { 4 } else { 0 };
            let target = match (self.machine, kind) {
                (AMD64, 1) | (ARM64, 14) => self.absolute(value),
                (AMD64, 2) | (I386, 6) | (ARM64, 1) => self.absolute(value),
                (AMD64, 3) | (I386, 7) | (ARM64, 2) => self.label(value as u32),
                (AMD64, 4..=9) => relative(4 + i64::from(kind - 4) + signed(32, 0) - addend)?,
                (I386, 20) | (ARM64, 17) => relative(4 + signed(32, 0) - addend)?,
                (AMD64 | I386, 10) | (ARM64, 13) => self.sections.get(value as usize - 1)?.name.clone(),
                (AMD64 | I386, 11) | (ARM64, 8) => secrel(value)?,
                (ARM64, 3) => relative(signed(26, 0) * 4)?,
                (ARM64, 15) => relative(signed(19, 5) * 4)?,
                (ARM64, 16) => relative(signed(14, 5) * 4)?,
                (ARM64, 4 | 5) => {
                    let by = signed(19, 5) << 2 | (value >> 29 & 3) as i64;
                    if kind == 5 {
                        relative(by)?
                    } else {
                        pages.insert(symbol, (i64::from(here) & !0xfff) + (by << 12));
                        continue;
                    }
                }
                (ARM64, 6 | 7) => {
                    let offset = if kind == 7 { immediate << scale } else { immediate };
                    self.label(u32::try_from(pages.get(&symbol)? + offset as i64).ok()?)
                }
                (ARM64, 10) => {
                    high.insert(symbol, immediate << 12);
                    continue;
                }
                (ARM64, 9 | 11) => {
                    let offset = if kind == 11 { immediate << scale } else { immediate };
                    secrel(high.get(&symbol)? + offset)?
                }
                _ => return None,
            };
            sites.push_str(&format!("\n  +{at:#x}: {target}"));
        }
        for &(at, _, kind) in &from.relocations {
            let (size, mask) = field(self.machine, kind)?;
            let field = own.get_mut(at as usize..at as usize + size)?;
            field.iter_mut().zip(mask.to_le_bytes()).for_each(|(byte, mask)| *byte &= !mask);
        }
        // The linker writes the alignment of the template into `_tls_used`.
        let aligned = place.is_tls_directory();
        (own == bytes || aligned).then(|| format!("{bytes:02x?}{sites}"))
    }

    /// The code and data the objects brought, by what they are.
    fn parts(&self, inputs: &mut Inputs) -> Result<Vec<String>, String> {
        let mut parts = Vec::new();
        let (exceptions, size) = self.directory(3);
        for place in self.places.iter().filter(|place| place.size != 0) {
            let refuse = |what: &str| format!("{}: {what}: {}", self.path.display(), place.name());
            let section = self.sections.get(place.section as usize - 1).ok_or_else(|| refuse("no such section"))?;
            if place.start.checked_add(place.size).is_none_or(|end| end > section.size) {
                return Err(refuse("a contribution ends after its section"));
            }
            let start = section.address + place.start;
            // The linker sorts the rows of the exception table.
            if place.synthetic() || start >= exceptions && start < exceptions + size {
                continue;
            }
            let from = inputs.sections(place)?;
            // Sections of equal bytes may be relocated apart. One that has a
            // relocation where this holds a plain number is another.
            let mut contents: BTreeSet<_> = from.iter().filter_map(|from| self.contents(place, from)).collect();
            if contents.len() > 1 {
                contents.retain(|text| !text.contains("the value 0x"));
            }
            if contents.is_empty() && from.iter().all(|from| from.data.is_some()) {
                return Err(refuse("the object has other bytes for a part"));
            }
            parts.push(format!("{}: {contents:#?}", place.name()));
        }
        parts.sort();
        Ok(parts)
    }

    /// The code of the linker's import thunks, by the slot each reads.
    fn thunk(&self, place: &Place) -> Option<String> {
        let start = self.sections.get(place.section as usize - 1)?.address + place.start;
        let bytes = self.bytes(start, place.size)?;
        let slot = match self.machine {
            AMD64 if bytes.starts_with(&[0xff, 0x25]) => start.wrapping_add(6).wrapping_add(word(&bytes, 2)?),
            I386 if bytes.starts_with(&[0xff, 0x25]) => u32::try_from(u64::from(word(&bytes, 2)?) - self.base).ok()?,
            ARM64 if word(&bytes, 0)? & 0x9f00_001f == 0x9000_0010 => {
                let (adrp, ldr) = (word(&bytes, 0)?, word(&bytes, 4)?);
                let pages = (adrp >> 5 & 0x7_ffff) << 2 | adrp >> 29 & 3;
                let page = (start & !0xfff).wrapping_add_signed((pages << 11).cast_signed() >> 11 << 12);
                page.wrapping_add((ldr >> 10 & 0xfff) * 8)
            }
            _ => return None,
        };
        Some(self.label(slot))
    }

    fn thunks(&self) -> Result<BTreeSet<String>, String> {
        let code = self.places.iter().filter(|p| p.size != 0 && p.module().starts_with("Import:") && p.is_code());
        code.map(|place| match self.thunk(place) {
            Some(slot) => Ok(format!("{}: {slot}", place.module())),
            None => Err(format!("{}: {} holds no import thunk", self.path.display(), place.name())),
        })
        .collect()
    }

    fn exports(&self) -> Option<BTreeMap<String, String>> {
        let (table, _) = self.directory(0);
        let mut exports = BTreeMap::new();
        if table != 0 {
            let [count, functions, names, ordinals] = [24, 28, 32, 36].map(|at| self.word(table + at));
            for i in 0..count? {
                let ordinal = number(&self.bytes(ordinals? + i * 2, 2)?, 0, 2)? as u32;
                let address = self.word(functions? + ordinal * 4)?;
                exports.insert(self.string(self.word(names? + i * 4)?)?, self.label(address));
            }
        }
        Some(exports)
    }

    /// The rows of the exception table: what each covers and its unwind data.
    fn exceptions(&self) -> Result<BTreeSet<String>, String> {
        let (table, size) = self.directory(3);
        let row = if self.machine == ARM64 { 8 } else { 12 };
        let mut rows = BTreeSet::new();
        let mut last = 0;
        for at in (table..table + size).step_by(row) {
            let cut = || format!("{}: the exception table is cut short", self.path.display());
            let start = self.word(at).ok_or_else(cut)?;
            if start < last {
                return Err(format!("{}: the exception table is not sorted at {start:#x}", self.path.display()));
            }
            last = start;
            let unwind = self.word(at + row as u32 - 4).ok_or_else(cut)?;
            let mut text = self.label(start);
            if self.machine != ARM64 {
                text += &format!(" for {:#x} bytes", self.word(at + 4).ok_or_else(cut)?.wrapping_sub(start));
            }
            // ARM64 can pack the data into the row.
            let packed = self.machine == ARM64 && unwind & 3 != 0;
            text += &if packed { format!(": {unwind:#x}") } else { format!(": {}", self.label(unwind)) };
            rows.insert(text);
        }
        Ok(rows)
    }
}

/// How many bytes a relocation's field has, and the bits of them it sets.
fn field(machine: u16, kind: u16) -> Option<(usize, u64)> {
    Some(match (machine, kind) {
        (AMD64, 1) | (ARM64, 14) => (8, u64::MAX),
        (AMD64, 2..=9 | 11) | (I386, 6 | 7 | 11 | 20) | (ARM64, 1 | 2 | 8 | 17) => (4, 0xffff_ffff),
        (AMD64 | I386, 10) | (ARM64, 13) => (2, 0xffff),
        (ARM64, 3) => (4, 0x03ff_ffff),
        (ARM64, 4 | 5) => (4, 0x60ff_ffe0),
        (ARM64, 6 | 7 | 9..=11) => (4, 0x003f_fc00),
        (ARM64, 15) => (4, 0x00ff_ffe0),
        (ARM64, 16) => (4, 0x0007_ffe0),
        _ => return None,
    })
}

/// A section of an object.
struct Input {
    size: u32,
    crc: u32,
    /// Its bytes, if the object holds any.
    data: Option<Vec<u8>>,
    /// Its relocations: where, the symbol's index and the type.
    relocations: Vec<(u32, u32, u16)>,
}

/// The objects a link takes, read as contributions ask for them.
pub(crate) struct Inputs {
    /// Where the members of the archive came from.
    members: PathBuf,
    objects: BTreeMap<String, Vec<Input>>,
}

impl Inputs {
    pub(crate) fn new(members: &Path) -> Inputs {
        Inputs { members: members.to_owned(), objects: BTreeMap::new() }
    }

    /// The object sections that `place` may hold.
    fn sections(&mut self, place: &Place) -> Result<Vec<&Input>, String> {
        let module = place.module();
        if !self.objects.contains_key(module) {
            let own = Path::new(module);
            let path =
                if own.is_file() { own.to_owned() } else { self.members.join(own.file_name().unwrap_or_default()) };
            let bytes = std::fs::read(&path).map_err(|e| format!("the module {module}: {e}"))?;
            let sections = sections(&bytes).ok_or_else(|| format!("{}: not a COFF object", path.display()))?;
            self.objects.insert(module.to_owned(), sections);
        }
        let held = |s: &&Input| s.size == place.size && (s.data.is_none() || s.crc == place.crc);
        let found: Vec<&Input> = self.objects[module].iter().filter(held).collect();
        if found.is_empty() { Err(format!("the object has no section for {}", place.name())) } else { Ok(found) }
    }
}

/// The checksum a PDB gives of a section's bytes: a CRC-32 that starts from 0
/// and is not inverted at the end.
fn checksum(bytes: &[u8]) -> u32 {
    bytes.iter().fold(0, |crc, byte| {
        (0..8).fold(crc ^ u32::from(*byte), |crc, _| crc >> 1 ^ if crc & 1 == 1 { 0xedb8_8320 } else { 0 })
    })
}

fn sections(object: &[u8]) -> Option<Vec<Input>> {
    let headers = 20 + number(object, 16, 2)? as usize;
    (0..number(object, 2, 2)? as usize)
        .map(|i| {
            let header = headers + i * 40;
            let [size, raw, relocations] = [16, 20, 24].map(|at| word(object, header + at));
            let (size, raw, relocations) = (size?, raw? as usize, relocations? as usize);
            let count = number(object, header + 32, 2)? as usize;
            let uninitialized = word(object, header + 36)? & 0x80 != 0;
            let data = if uninitialized { None } else { Some(object.get(raw..raw + size as usize)?.to_vec()) };
            Some(Input {
                size,
                crc: data.as_deref().map_or(0, checksum),
                data,
                relocations: (relocations..)
                    .step_by(10)
                    .take(count)
                    .map(|at| Some((word(object, at)?, word(object, at + 4)?, number(object, at + 8, 2)? as u16)))
                    .collect::<Option<_>>()?,
            })
        })
        .collect()
}

/// Whether `live`, which patches made, says what `scratch` does. It may keep
/// what a patch no longer needs: import thunks, slots and rows of the exception
/// table. In a link that leaves unused code out (`collects`), it may also keep
/// code and data that only an earlier link used. Nothing that `scratch` holds
/// refers to those, as its parts name what they refer to. A thread-local among
/// them only makes the template larger. No list that the
/// start-up code walks may keep such an entry.
pub(crate) fn same_meaning(live: &Image, scratch: &Image, inputs: &mut Inputs, collects: bool) -> Result<(), String> {
    let show = |live: &str, scratch: &str| format!("\n  live    {live}\n  scratch {scratch}");
    let (mut a, b) = (live.parts(inputs)?, scratch.parts(inputs)?);
    if collects {
        // Both are sorted.
        let mut wanted = b.iter().peekable();
        a.retain(|part| {
            while wanted.next_if(|want| *want < part).is_some() {}
            wanted.next_if(|want| *want == part).is_some() || part.contains(".CRT")
        });
    }
    if a != b {
        let at = a.iter().zip(&b).position(|(p, q)| p != q).unwrap_or(a.len().min(b.len()));
        let part = |parts: &[String]| parts.get(at).cloned().unwrap_or_default();
        return Err(format!("the image differs from the scratch link in a part:{}", show(&part(&a), &part(&b))));
    }
    let (a, b) = (live.label(live.entry), scratch.label(scratch.entry));
    if a != b {
        return Err(format!("the entry point differs:{}", show(&a, &b)));
    }
    let (a, b) = (live.exports(), scratch.exports());
    if a.is_none() || a != b {
        return Err(format!("the exports differ:{}", show(&format!("{a:?}"), &format!("{b:?}"))));
    }
    for (name, place) in &scratch.places.publics {
        let label = |image: &Image, &(section, offset): &(u32, u32)| {
            let section = (section as usize).checked_sub(1).and_then(|at| image.sections.get(at));
            section.map(|section| image.label(section.address + offset))
        };
        let (a, b) = (live.places.publics.get(name).map(|place| label(live, place)), label(scratch, place));
        if a.as_ref() != Some(&b) {
            return Err(format!("the PDB's public {name} differs:{}", show(&format!("{a:?}"), &format!("{b:?}"))));
        }
    }
    let names = |image: &Image| image.slots.values().cloned().collect::<BTreeSet<_>>();
    for (what, have, want) in [
        ("import", names(live), names(scratch)),
        ("import thunk", live.thunks()?, scratch.thunks()?),
        ("row of the exception table", live.exceptions()?, scratch.exceptions()?),
    ] {
        if let Some(missing) = want.difference(&have).next() {
            return Err(format!("the image has no {what} {missing}"));
        }
    }
    Ok(())
}
