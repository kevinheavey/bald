//! The output a re-placing patch starts from: where its sections, bodies,
//! table entries and data are.
pub mod append;
pub mod edit;

use bald_wasm_replace_check::indices::{FunctionIndex, TableSlot};
use bald_wasm_room::{Section, uleb};
use hashbrown::{HashMap, HashSet};

fn u32_at(bytes: &[u8], at: &mut usize) -> Option<u32> {
    u32::try_from(uleb(bytes, at)?).ok()
}

fn name<'a>(bytes: &'a [u8], at: &mut usize) -> Option<&'a str> {
    let len = usize::try_from(uleb(bytes, at)?).ok()?;
    let name = std::str::from_utf8(bytes.get(*at..*at + len)?).ok()?;
    *at += len;
    Some(name)
}

/// The wire immediate is signed even when its bits are a wasm32 address.
struct I32Const(i32);

impl I32Const {
    fn address(bits: u64) -> Self {
        Self(bits as i32)
    }

    fn bits(self) -> u32 {
        self.0 as u32
    }

    fn read(bytes: &[u8], at: &mut usize) -> Option<Self> {
        if *bytes.get(*at)? != 0x41 {
            return None;
        }
        *at += 1;
        // A signed LEB, whose sign bit addresses from 2 GiB up set: they are
        // its low 32 bits.
        let (mut value, mut shift) = (0i64, 0);
        loop {
            let byte = *bytes.get(*at)?;
            *at += 1;
            value |= i64::from(byte & 0x7f) << shift.min(63);
            shift += 7;
            if byte & 0x80 == 0 {
                value |= if byte & 0x40 != 0 && shift < 64 { -1 << shift } else { 0 };
                break;
            }
        }
        (bytes.get(*at) == Some(&0x0b) && shift <= 35).then(|| *at += 1)?;
        Some(Self(value as i32))
    }

    fn write_leb(self, out: &mut Vec<u8>) {
        bald_binary_write::write_sleb128(out, i64::from(self.0));
    }
}

/// Data a patch replaces, by (address, size): the room a successor that
/// keeps one of those addresses may fill.
#[derive(Default)]
pub struct DataRoom(Vec<(u64, u64)>);

impl DataRoom {
    pub fn new(mut data: Vec<(u64, u64)>) -> Self {
        data.sort_unstable();
        DataRoom(data)
    }

    /// Whether `len` bytes fit where a datum began at `address`: its
    /// neighbours keep their own places.
    pub fn fits(&self, address: u64, len: u64) -> bool {
        let start = self.0.partition_point(|&(at, _)| at < address);
        self.0[start..].iter().take_while(|&&(at, _)| at == address).any(|&(_, size)| len <= size)
    }
    pub fn data(&self) -> &[(u64, u64)] {
        &self.0
    }
}

/// The sizes at the start of `dylink.0`: the memory's size and alignment
/// (a power of two) and the table's, and where the rest of it starts.
#[derive(Clone, Copy)]
struct Dylink {
    sizes: [u32; 4],
    rest: usize,
}

impl Dylink {
    fn read(bytes: &[u8], section: Section) -> Option<Option<Self>> {
        let (name, mut at) = bald_wasm_room::custom_name(bytes, section)?;
        if name != b"dylink.0" {
            return Some(None);
        }
        let payload = bytes.get(..section.end)?;
        let id = *payload.get(at)?;
        at += 1;
        let len = usize::try_from(uleb(payload, &mut at)?).ok()?;
        let rest = at.checked_add(len)?;
        let mut sizes = [0; 4];
        for size in &mut sizes {
            *size = u32_at(payload, &mut at)?;
        }
        (id == 1 && at == rest).then_some(Some(Self { sizes, rest }))
    }
}

pub struct Image<'a> {
    bytes: &'a [u8],
    pub sections: Vec<Section>,
    /// Function imports by (module, name), in index order.
    pub imports: HashMap<(&'a str, &'a str), u32>,
    pub import_count: u32,
    pub import_types: Vec<u32>,
    pub types: bald_wasm_types::types::InputTypes,
    /// Each type's parameter count, for a plain function type.
    params: Vec<Option<u32>>,
    function_types: Vec<u32>,
    /// Each defined function's body: where its contents (after its size)
    /// start in the file, and how long they are.
    bodies: Vec<(usize, usize)>,
    /// Table slots by function index.
    pub table: HashMap<FunctionIndex, TableSlot>,
    /// The function indices the module exports.
    pub exports: hashbrown::HashSet<u32>,
    /// The names the module exports, of every kind.
    pub export_names: hashbrown::HashSet<&'a str>,
    /// The table's limits (flags, minimum, maximum), when it has one.
    pub limits: Option<(u8, u32, Option<u32>)>,
    /// Whether the memory has 64-bit addresses.
    pub memory64: bool,
    /// The one element segment's base and length.
    pub elements: Option<(u32, u32)>,
    /// The slot a link gives its first table entry (`--table-base`), which
    /// a module with no entries does not show.
    pub table_base: u32,
    /// What the module's `dylink.0` section tells a dynamic loader.
    dylink: Option<Dylink>,
    /// Globals by name; None for a name several have (one is local to an input).
    pub globals: HashMap<&'a str, Option<u32>>,
    /// Active data segments: address, file offset of their bytes, length.
    segments: Vec<(u64, usize, usize)>,
}

use bald_wasm_replace_check::indices::BodyIndex;
impl<'a> Image<'a> {
    /// The only global named `name`.
    pub fn global(&self, name: &str) -> Result<u32, String> {
        self.globals.get(name).copied().flatten().ok_or_else(|| format!("{name} is not one global the link has"))
    }
    pub fn body_count(&self) -> usize {
        self.bodies.len()
    }
    pub fn defined(&self, function: FunctionIndex) -> Option<BodyIndex> {
        function.body(self.import_count)
    }
    pub fn body(&self, index: BodyIndex) -> Option<(usize, usize)> {
        self.bodies.get(index.0 as usize).copied()
    }
    /// Where body `index` starts among CODE's contents, as debug information
    /// counts, and how long it is: a patch's own (`placed`), else the image's.
    pub fn code_offset(&self, placed: &HashMap<u32, (usize, usize)>, index: BodyIndex) -> Option<(u64, u64)> {
        let (at, span) = placed.get(&index.0).copied().or_else(|| self.body(index))?;
        Some(((at - self.section::<10>()?.payload) as u64, span as u64))
    }
    pub fn body_bytes(&self, index: BodyIndex) -> Option<&'a [u8]> {
        self.body(index).map(|(at, len)| &self.bytes[at..at + len])
    }
    /// The names of the functions `wanted`, by index, from the name section.
    pub fn function_names(&self, wanted: &HashSet<u32>) -> Option<HashMap<u32, &'a [u8]>> {
        let named = |s: &Section| bald_wasm_room::custom_name(self.bytes, *s).filter(|(n, _)| *n == b"name");
        let (end, mut at) = self.sections.iter().filter(|s| s.id == 0).find_map(|s| Some((s.end, named(s)?.1)))?;
        while at < end {
            let id = self.bytes[at];
            at += 1;
            let len = uleb(self.bytes, &mut at)? as usize;
            if id == 1 {
                let count = uleb(self.bytes, &mut at)?;
                let mut entry = || {
                    let index = u32_at(self.bytes, &mut at)?;
                    let len = uleb(self.bytes, &mut at)? as usize;
                    at += len;
                    Some((index, self.bytes.get(at - len..at)?))
                };
                let mut names = HashMap::new();
                for _ in 0..count {
                    let (index, name) = entry()?;
                    if wanted.contains(&index) {
                        names.insert(index, name);
                    }
                }
                return Some(names);
            }
            at += len;
        }
        None
    }
    pub fn body_type(&self, index: BodyIndex) -> Option<u32> {
        self.function_types.get(index.0 as usize).copied()
    }
    pub fn section<const ID: u8>(&self) -> Option<Section> {
        let id = ID;
        self.sections.iter().copied().find(|s| s.id == id)
    }

    pub fn is_room(&self, index: usize) -> bool {
        self.sections.get(index).is_some_and(|&s| {
            s.id == 0
                && bald_wasm_room::custom_name(self.bytes, s).is_some_and(|(n, _)| n == bald_wasm_room::NAME.as_bytes())
        })
    }

    /// The bytes `len` long at memory `address`, if an active segment holds them.
    pub fn data(&self, address: u64, len: usize) -> Option<&'a [u8]> {
        self.data_at(address, len).map(|at| &self.bytes[at..at + len])
    }

    /// Where in the file an active segment holds the `len` bytes at memory
    /// `address`.
    pub fn data_at(&self, address: u64, len: usize) -> Option<usize> {
        let index = self.segments.partition_point(|s| s.0 <= address).checked_sub(1)?;
        let (start, at, size) = self.segments[index];
        let offset = usize::try_from(address - start).ok()?;
        (offset.checked_add(len)? <= size).then_some(at + offset)
    }

    /// Whether any active segment initializes a byte of `address..+len`.
    pub fn initializes(&self, address: u64, len: usize) -> bool {
        let end = address.saturating_add(len as u64);
        self.segments.iter().any(|&(start, _, size)| start < end && address < start.saturating_add(size as u64))
    }

    /// `table_base` is the link's `--table-base`.
    pub fn read(bytes: &'a [u8], table_base: u64) -> Result<Self, String> {
        let table_base = u32::try_from(table_base).map_err(|_| "the table starts past its largest index")?;
        let sections = bald_wasm_room::sections(bytes).ok_or("the output is not a WebAssembly module")?;
        let mut image = Image {
            bytes,
            sections,
            imports: HashMap::new(),
            import_count: 0,
            import_types: Vec::new(),
            types: Default::default(),
            params: Vec::new(),
            function_types: Vec::new(),
            bodies: Vec::new(),
            table: HashMap::new(),
            exports: Default::default(),
            export_names: Default::default(),
            limits: None,
            memory64: false,
            elements: None,
            table_base,
            dylink: None,
            globals: HashMap::new(),
            segments: Vec::new(),
        };
        let unreadable = |what: &str| format!("the output's {what} is unreadable");
        for s in image.sections.clone() {
            let payload = &bytes[..s.end];
            let mut at = s.payload;
            if s.id == 0 {
                let dylink = Dylink::read(bytes, s).ok_or_else(|| unreadable("custom section"))?;
                image.dylink = image.dylink.or(dylink);
            }
            match s.id {
                1 => {
                    image.types.read(&bytes[s.payload..s.end]).map_err(|_| unreadable("type section"))?;
                    for _ in 0..u32_at(payload, &mut at).ok_or_else(|| unreadable("types"))? {
                        if payload.get(at) != Some(&0x60) {
                            image.params.push(None);
                            break;
                        }
                        at += 1;
                        let params = u32_at(payload, &mut at).ok_or_else(|| unreadable("types"))?;
                        at += params as usize;
                        let results = u32_at(payload, &mut at).ok_or_else(|| unreadable("types"))?;
                        at += results as usize;
                        image.params.push(Some(params));
                    }
                }
                2 => {
                    for _ in 0..u32_at(payload, &mut at).ok_or_else(|| unreadable("imports"))? {
                        let module = name(payload, &mut at).ok_or_else(|| unreadable("imports"))?;
                        let field = name(payload, &mut at).ok_or_else(|| unreadable("imports"))?;
                        let kind = *payload.get(at).ok_or_else(|| unreadable("imports"))?;
                        at += 1;
                        match kind {
                            0 => {
                                image.imports.insert((module, field), image.import_count);
                                image.import_count += 1;
                                image.import_types.push(u32_at(payload, &mut at).ok_or_else(|| unreadable("imports"))?);
                            }
                            _ => return Err("the output imports a table, memory, global or tag".into()),
                        }
                    }
                }
                3 => {
                    for _ in 0..u32_at(payload, &mut at).ok_or_else(|| unreadable("functions"))? {
                        image.function_types.push(u32_at(payload, &mut at).ok_or_else(|| unreadable("functions"))?);
                    }
                }
                4 => {
                    if u32_at(payload, &mut at) == Some(1) && payload.get(at) == Some(&0x70) {
                        at += 1;
                        let flags = *payload.get(at).ok_or_else(|| unreadable("table"))?;
                        at += 1;
                        let min = u32_at(payload, &mut at).ok_or_else(|| unreadable("table"))?;
                        let max = if flags & 1 != 0 {
                            Some(u32_at(payload, &mut at).ok_or_else(|| unreadable("table"))?)
                        } else {
                            None
                        };
                        image.limits = Some((flags, min, max));
                    }
                }
                5 => {
                    let count = u32_at(payload, &mut at).ok_or_else(|| unreadable("memory"))?;
                    image.memory64 = count != 0 && *payload.get(at).ok_or_else(|| unreadable("memory"))? & 4 != 0;
                }
                7 => {
                    for _ in 0..u32_at(payload, &mut at).ok_or_else(|| unreadable("exports"))? {
                        image.export_names.insert(name(payload, &mut at).ok_or_else(|| unreadable("exports"))?);
                        let kind = *payload.get(at).ok_or_else(|| unreadable("exports"))?;
                        at += 1;
                        let index = u32_at(payload, &mut at).ok_or_else(|| unreadable("exports"))?;
                        if kind == 0 {
                            image.exports.insert(index);
                        }
                    }
                }
                9 => {
                    let segments = u32_at(payload, &mut at).ok_or_else(|| unreadable("elements"))?;
                    if segments != 1 {
                        image.elements = None;
                    }
                    for _ in 0..segments {
                        if u32_at(payload, &mut at) != Some(0) {
                            return Err("the output's table has elements a patch cannot follow".into());
                        }
                        let base = I32Const::read(payload, &mut at).ok_or_else(|| unreadable("elements"))?.bits();
                        let count = u32_at(payload, &mut at).ok_or_else(|| unreadable("elements"))?;
                        if segments == 1 {
                            image.elements = Some((base, count));
                        }
                        for i in 0..count {
                            let function = u32_at(payload, &mut at).ok_or_else(|| unreadable("elements"))?;
                            image.table.entry(FunctionIndex(function)).or_insert(TableSlot(base + i));
                        }
                    }
                }
                10 => {
                    for _ in 0..u32_at(payload, &mut at).ok_or_else(|| unreadable("code"))? {
                        let len = usize::try_from(uleb(payload, &mut at).ok_or_else(|| unreadable("code"))?)
                            .map_err(|_| unreadable("code"))?;
                        image.bodies.push((at, len));
                        at += len;
                    }
                }
                11 => {
                    for _ in 0..u32_at(payload, &mut at).ok_or_else(|| unreadable("data"))? {
                        let flags = u32_at(payload, &mut at).ok_or_else(|| unreadable("data"))?;
                        let address = match flags {
                            0 => Some(u64::from(
                                I32Const::read(payload, &mut at).ok_or_else(|| unreadable("data"))?.bits(),
                            )),
                            _ => return Err("the output has data segments a patch cannot follow".into()),
                        };
                        let len = usize::try_from(uleb(payload, &mut at).ok_or_else(|| unreadable("data"))?)
                            .map_err(|_| unreadable("data"))?;
                        image.segments.extend(address.map(|address| (address, at, len)));
                        at += len;
                    }
                }
                0 if bald_wasm_room::custom_name(bytes, s).is_some_and(|(n, _)| n == b"name") => {
                    let (_, mut at) = bald_wasm_room::custom_name(bytes, s).ok_or_else(|| unreadable("names"))?;
                    while at < s.end {
                        let id = payload[at];
                        at += 1;
                        let len = usize::try_from(uleb(payload, &mut at).ok_or_else(|| unreadable("names"))?)
                            .map_err(|_| unreadable("names"))?;
                        let end = at + len;
                        if id == 7 {
                            let mut p = at;
                            for _ in 0..u32_at(payload, &mut p).ok_or_else(|| unreadable("names"))? {
                                let index = u32_at(payload, &mut p).ok_or_else(|| unreadable("names"))?;
                                let name = name(payload, &mut p).ok_or_else(|| unreadable("names"))?;
                                unique(&mut image.globals, name, index);
                            }
                        }
                        at = end;
                    }
                }
                _ => {}
            }
        }
        if image.function_types.len() != image.bodies.len() {
            return Err("the output's functions and bodies disagree".into());
        }
        image.segments.sort_unstable();
        Ok(image)
    }
}

/// Record `name`'s definition (place, object) unless one is recorded: an
/// input that stays outranks a replaced one, whose definition may go.
pub fn keep_first<'s, T>(
    map: &mut hashbrown::HashMap<&'s str, Option<(T, usize)>>,
    replaced: &hashbrown::HashSet<usize>,
    name: &'s str,
    definition: (T, usize),
) {
    let slot = map.entry(name).or_insert(None);
    if slot.as_ref().is_none_or(|&(_, o)| replaced.contains(&o) && !replaced.contains(&definition.1)) {
        *slot = Some(definition);
    }
}

/// Move the `writes` at or past `end` (where a rewritten section ended,
/// when one was) by `shift`, as the bytes after it moved.
pub fn shifted(writes: &mut [(u64, Vec<u8>)], end: Option<usize>, shift: u64) {
    let Some(end) = end else { return };
    for (at, _) in writes.iter_mut().filter(|(at, _)| *at >= end as u64) {
        *at = at.wrapping_add(shift);
    }
}

/// Record `value` for `key`, or that `key` has no one value.
pub fn unique<K: std::hash::Hash + Eq, V: PartialEq>(map: &mut HashMap<K, Option<V>>, key: K, value: V) {
    map.entry(key).and_modify(|old| *old = old.take().filter(|old| *old == value)).or_insert(Some(value));
}

/// A function local to an input may have a namesake in any other unit.
/// Use the same identity to reserve its slot and to track its move.
pub type LocalFunctions<'s> = HashMap<(&'s str, &'s str), Option<u32>>;

#[inline(always)]
fn local_key<'s>(unit: &'s str, name: &'s str) -> (&'s str, &'s str) {
    (unit, name)
}

#[inline(always)]
pub fn record_local<'s>(locals: &mut LocalFunctions<'s>, unit: &'s str, name: &'s str, body: u32) {
    unique(locals, local_key(unit, name), body);
}

#[inline(always)]
pub fn find_local(locals: &LocalFunctions<'_>, unit: &str, name: &str) -> Option<u32> {
    locals.get(&local_key(unit, name)).copied().flatten()
}

#[cfg(test)]
mod local_tests;

/// `name`'s place in `map` (functions or data, by name: place and object)
/// where an object not `replaced` defines it: a definition only a replaced
/// object had is gone.
pub fn kept<T: Copy>(
    map: &hashbrown::HashMap<&str, Option<(T, usize)>>,
    replaced: &hashbrown::HashSet<usize>,
    name: &str,
) -> Option<T> {
    map.get(name).copied().flatten().filter(|&(_, o)| !replaced.contains(&o)).map(|(at, _)| at)
}

#[cfg(test)]
mod offset_tests;
