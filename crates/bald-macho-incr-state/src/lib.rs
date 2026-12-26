//! Incremental Mach-O placement state. The patcher recovers symbols, unwind
//! entries, function starts and data-in-code from the image by atom address.
//! This records atom boundaries, spare capacity, visible names and import slots.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_id::NonMaxU32;
use bald_macho_incr_slots_state::layout::{
    ATOM, CHECKSUM, DEF, GLOBAL, HEADER, IMPORT, IMPORT_REF, LOCAL_GOT, OBJECT, REF, SECTION, TABLE_WIDTHS, TABLES,
    WEAK_COPY, find, fixed16, table, u32_at, u64_at,
};
use bald_macho_incr_slots_state::{local_slots, objc_slots, selector_refs};

/// The state of the image whose `LC_UUID` is `uuid`.
pub struct IncrState {
    /// Dylib ordinals made optional by their imports, rather than explicit
    /// weak-library options: a patch can make these required again.
    pub optional_dylibs: Vec<u32>,
    /// The install names of the dylibs the full link dropped as unused
    /// (`-dead_strip_dylibs`, auto-linked): a new reference may load one.
    pub left_out_dylibs: Vec<String>,
    pub uuid: [u8; 16],
    /// How much of the string table holds names, before the zero padding
    /// a patch appends to; 0 when unknown.
    pub strings_used: u64,
    /// The linked objects' bytes, as the full link read them: what a patch
    /// weighs its changed objects against.
    pub object_bytes: u64,
    /// A classic patch must refresh coalescing metadata when exports change.
    pub has_weak_exports: bool,
    pub has_weak_dylib_exports: bool,
    /// One of those names is Rust's: an executable exports a strong
    /// definition of it, but of no other mangled Rust name.
    pub has_weak_rust_dylib_exports: bool,
    pub sections: Vec<SectionState>,
    pub globals: Vec<GlobalState>,
    pub imports: Vec<ImportState>,
    /// Internal names some code loads through a GOT slot of the image's.
    pub local_got: Vec<(String, u64)>,
    pub local_symbol_slots: local_slots::LocalSlots,
    pub objects: Vec<ObjectState>,
}

/// An output section, by index.
#[derive(PartialEq, Eq)]
pub struct SectionState {
    pub segname: String,
    pub sectname: String,
    pub flags: u32,
    pub align_pow2: u32,
    pub addr: u64,
    /// File offset; 0 for zerofill.
    pub offset: u64,
    /// Its whole extent, reserve included.
    pub size: u64,
    /// Where its free reserve begins, relative to `addr`.
    pub cursor: u64,
}

/// A defined external or private-extern name.
pub struct GlobalState {
    pub name: String,
    pub addr: u64,
    /// None (stored as `u32::MAX`) for a linker-made definition.
    pub definer: Option<NonMaxU32>,
    pub flags: u16,
}

impl GlobalState {
    /// Some object other than the definer refers to it.
    pub const SEEN_OUTSIDE: u16 = 1;
    pub const WEAK: u16 = 2;
    /// Its address holds a thunk a later patch may point elsewhere.
    pub const THUNK: u16 = 4;
    /// An `N_ABS` symbol: `addr` is its value, which no slide moves.
    pub const ABSOLUTE: u16 = 8;
    /// A retained relocation uses a nonzero displacement from this address.
    /// Its code must remain here: an entry thunk cannot preserve that offset.
    pub const INTERIOR: u16 = 16;
    /// Storage allocated for tentative input definitions.
    pub const COMMON: u16 = 32;
    /// An original IR definition, including names optimized out of codegen.
    pub const LTO: u16 = 64;
    /// Its definition is private extern, which no export keeps alive.
    pub const PRIVATE: u16 = 128;
    /// An archive member defines it, and so does a library the link read, or
    /// an object declares it tentatively. A reference to it may have needed
    /// no member, whatever the order they were read in.
    pub const SUPPLIED: u16 = 256;
    /// Some object declares it tentatively, which the encoder derives.
    pub const TENTATIVE: u16 = 512;
}

/// A name bound to a dylib, with the image's slots for it, 0 for none.
pub struct ImportRecord<S> {
    pub name: S,
    pub kind: ImportKind,
    pub got: Option<u64>,
    pub tlv: Option<u64>,
}
pub type ImportState = ImportRecord<String>;
pub type Import<'a> = ImportRecord<&'a str>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ImportKind {
    /// `held`: dead code that a patch kept uses it, so no patch takes it out.
    Ordinary {
        ordinal: i64,
        weak: bool,
        weak_definition: bool,
        held: bool,
        stub: Option<u64>,
    },
    Selector(objc_slots::ObjcSlot),
}
impl<S> ImportRecord<S> {
    pub fn ordinal(&self) -> i64 {
        if let ImportKind::Ordinary { ordinal, .. } = self.kind { ordinal } else { 0 }
    }
    pub fn weak(&self) -> bool {
        matches!(self.kind, ImportKind::Ordinary { weak: true, .. })
    }
    pub fn weak_definition(&self) -> bool {
        matches!(self.kind, ImportKind::Ordinary { weak_definition: true, .. })
    }
    pub fn held(&self) -> bool {
        matches!(self.kind, ImportKind::Ordinary { held: true, .. })
    }
    pub fn stub(&self) -> Option<u64> {
        if let ImportKind::Ordinary { stub, .. } = self.kind { stub } else { None }
    }
    pub fn objc(&self) -> Option<objc_slots::ObjcSlot> {
        if let ImportKind::Selector(slot) = self.kind { Some(slot) } else { None }
    }
}

/// An input object, by its name in the link (`path` or `archive(member)`).
pub struct ObjectState {
    pub name: String,
    /// Active common declarations, whose allocation a patch cannot rebuild.
    pub commons: u64,
    pub atoms: Vec<AtomState>,
    /// The globals and imports it refers to and does not define, by name.
    pub refs: Vec<String>,
    pub selector_refs: selector_refs::SelectorRefs,
    /// Sorted names this object declares as weak undefined references.
    pub weak_refs: Vec<String>,
    /// Sorted declarations with no reference from a retained atom.
    pub dead_refs: Vec<String>,
    /// The weak names it holds a copy of, winning or not, by name, and
    /// whether its copy is hidden: which copy wins, and whether the name
    /// stays visible, depends on them all.
    pub weak_copies: Vec<(String, bool)>,
    /// Those of its `refs` it declares tentatively, sorted.
    pub tentative: Vec<String>,
}

/// A live atom: where it is, and how far it may grow there.
#[derive(Clone, Copy)]
pub struct AtomState {
    /// A hash of the first symbol naming its start, else of its contents and
    /// relocations or position, to match a changed object's atom to its place.
    pub key: u64,
    pub addr: u64,
    pub size: u64,
    /// The room from `addr` that it may fill.
    pub slot: u64,
    pub out_sec: u32,
    /// Input section attributes, excluding its type.
    pub section_attrs: u32,
    /// It defines a name other objects may refer to, so it must stay put.
    pub pinned: bool,
    /// Another object's identical atom was folded into it: its bytes serve
    /// that object too.
    pub shared: bool,
    /// The image names a local label at its end, where the next atom may start.
    pub end_label: bool,
}

impl AtomState {
    fn append(&self, bytes: &mut Vec<u8>) {
        for value in [self.key, self.addr, self.size, self.slot] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        bytes.extend_from_slice(&self.out_sec.to_le_bytes());
        let held = u32::from(self.pinned) | u32::from(self.shared) << 1 | u32::from(self.end_label) << 2;
        let flags = self.section_attrs | held;
        bytes.extend_from_slice(&flags.to_le_bytes());
    }
}

const MAGIC: &[u8; 8] = b"BMOINCSA";
/// A reference only dead-stripped atoms make, in an object's global refs.
const DEAD_REF: u32 = 1 << 31;
/// Marks a reference that is a tentative definition.
const TENTATIVE_REF: u32 = 1 << 30;
const REF_FLAGS: u32 = DEAD_REF | TENTATIVE_REF;
/// A weak copy's entry: its global's index, with this bit if it is hidden.
const HIDDEN_COPY: u32 = 1 << 31;

impl IncrState {
    /// The flat form [`StateView`] reads in place: fixed-size records,
    /// globals and imports sorted by name, and one block of names.
    pub fn encode(&self, par: &bald_par::Par) -> Vec<u8> {
        let name_bytes = self.globals.iter().map(|g| g.name.len()).sum::<usize>()
            + self.imports.iter().map(|i| i.name.len()).sum::<usize>()
            + self.local_got.iter().map(|(name, _)| name.len()).sum::<usize>()
            + self.objects.iter().map(|o| o.name.len()).sum::<usize>();
        let mut names = Vec::with_capacity(name_bytes);
        let mut name = |text: &str| -> [u8; 8] {
            let offset = names.len() as u32;
            names.extend_from_slice(text.as_bytes());
            let mut field = [0u8; 8];
            Le::put_at::<u32>(&mut field, 0, offset);
            field[4..].copy_from_slice(&(text.len() as u32).to_le_bytes());
            field
        };
        let mut sections = Vec::with_capacity(self.sections.len() * SECTION);
        for section in &self.sections {
            sections.extend_from_slice(&fixed16(&section.segname));
            sections.extend_from_slice(&fixed16(&section.sectname));
            sections
                .extend_from_slice(&(u64::from(section.flags) | (u64::from(section.align_pow2) << 32)).to_le_bytes());
            for value in [section.addr, section.offset, section.size, section.cursor] {
                sections.extend_from_slice(&value.to_le_bytes());
            }
        }
        let mut globals_sorted: Vec<&GlobalState> = self.globals.iter().collect();
        // A patch retains a long sorted run followed by the new definitions.
        // The stable sort can merge that run without sorting it again.
        let by_name = |left: &&GlobalState, right: &&GlobalState| left.name.cmp(&right.name);
        globals_sorted.sort_by(by_name);
        let index_of: rustc_hash::FxHashMap<&str, u32> =
            (globals_sorted.iter().enumerate()).map(|(index, global)| (global.name.as_str(), index as u32)).collect();
        if index_of.len() != globals_sorted.len() {
            // Preserve the original tie order for colliding spellings. The
            // index still names the last row of each equal run.
            globals_sorted.clear();
            globals_sorted.extend(&self.globals);
            globals_sorted.sort_unstable_by(by_name);
        }
        // How many objects refer to each global, and which each defines.
        let mut users = vec![0u32; globals_sorted.len()];
        let mut live_users = vec![0u32; globals_sorted.len()];
        let mut defines: Vec<Vec<u32>> = vec![Vec::new(); self.objects.len()];
        let mut tentative = rustc_hash::FxHashSet::<u32>::default();
        // How many objects hold a weak copy of each, and a visible one;
        // serialize their copies once, retaining just the per-object counts.
        let mut copies = vec![(0u32, 0u32); globals_sorted.len()];
        let mut weak_copies = Vec::new();
        let mut imports_sorted: Vec<&ImportState> = self.imports.iter().collect();
        imports_sorted.sort_unstable_by(|left, right| left.name.cmp(&right.name));
        // Selector dependencies use numeric stub addresses, so their pseudo
        // names never enter an object's ordinary import-reference table.
        let mut import_of = rustc_hash::FxHashMap::with_capacity_and_hasher(imports_sorted.len(), Default::default());
        for (index, import) in
            imports_sorted.iter().enumerate().filter(|(_, i)| matches!(i.kind, ImportKind::Ordinary { .. }))
        {
            import_of.insert(import.name.as_str(), index as u32);
        }
        let mut import_users = vec![objc_slots::Users::default(); imports_sorted.len()];
        // A reference may name both a global and an import. Record the
        // indices while counting users, so even long Rust names need just
        // one lookup in each table. Runs stay in the original input order.
        let mut refs = Vec::new();
        let mut import_refs = Vec::new();
        let mut has_weak_import_refs = false;
        let mut ranges = Vec::with_capacity(self.objects.len());
        let mut starts = [0; 3];
        for object in &self.objects {
            for name in &object.refs {
                let dead = object.dead_refs.binary_search(name).is_ok();
                if let Some(&index) = index_of.get(name.as_str()) {
                    users[index as usize] += 1;
                    live_users[index as usize] += u32::from(!dead);
                    let common = if object.tentative.binary_search(name).is_ok() { TENTATIVE_REF } else { 0 };
                    let flags = common | if dead { DEAD_REF } else { 0 };
                    refs.extend_from_slice(&(index | flags).to_le_bytes());
                }
                if let Some(&index) = import_of.get(name.as_str()) {
                    let weak = object.weak_refs.binary_search(name).is_ok();
                    let counts = &mut import_users[index as usize];
                    counts.live += u32::from(!dead);
                    counts.strong += u32::from(!weak);
                    has_weak_import_refs |= weak;
                    let row = u64::from(index) | (u64::from(weak) << 32) | (u64::from(dead) << 33);
                    import_refs.extend_from_slice(&row.to_le_bytes());
                }
            }
            tentative.extend(object.tentative.iter().filter_map(|name| index_of.get(name.as_str())));
            for entry in (object.weak_copies.iter()).filter_map(|(name, hidden)| {
                let index = *index_of.get(name.as_str())?;
                let count = &mut copies[index as usize];
                count.0 += 1;
                count.1 += u32::from(!hidden);
                Some(if *hidden { index | HIDDEN_COPY } else { index })
            }) {
                weak_copies.extend_from_slice(&entry.to_le_bytes());
            }
            let ends = [refs.len() / REF, import_refs.len() / IMPORT_REF, weak_copies.len() / WEAK_COPY];
            ranges.push([0, 1, 2].map(|i| [starts[i] as u32, (ends[i] - starts[i]) as u32].map(u32::to_le_bytes)));
            starts = ends;
        }
        let mut globals = Vec::with_capacity(self.globals.len() * GLOBAL);
        let mut has_lto_definitions = false;
        for (index, global) in globals_sorted.iter().enumerate() {
            has_lto_definitions |= global.flags & GlobalState::LTO != 0;
            globals.extend_from_slice(&name(&global.name));
            globals.extend_from_slice(&global.addr.to_le_bytes());
            globals.extend_from_slice(&NonMaxU32::encode(global.definer).to_le_bytes());
            let declared = if tentative.contains(&(index as u32)) { GlobalState::TENTATIVE } else { 0 };
            globals.extend_from_slice(&u32::from(global.flags & !GlobalState::TENTATIVE | declared).to_le_bytes());
            globals.extend_from_slice(&users[index].to_le_bytes());
            globals.extend_from_slice(&copies[index].0.to_le_bytes());
            globals.extend_from_slice(&copies[index].1.to_le_bytes());
            globals.extend_from_slice(&live_users[index].to_le_bytes());
            if let Some(list) = (global.definer).and_then(|object| defines.get_mut(object.index())) {
                list.push(index as u32);
            }
        }
        let mut imports = Vec::with_capacity(self.imports.len() * IMPORT);
        for (import, users) in imports_sorted.into_iter().zip(import_users) {
            imports.extend_from_slice(&name(&import.name));
            let [first, second, third, selector, counts] = match import.kind {
                ImportKind::Ordinary { ordinal, weak, weak_definition, held, stub } => [
                    ordinal as u64,
                    u64::from(weak) | (u64::from(weak_definition) << 1) | (u64::from(held) << 2),
                    stub.unwrap_or(0),
                    0,
                    users.packed(),
                ],
                ImportKind::Selector(slot) => [slot.span, slot.selref, slot.string, slot.stub, slot.users.packed()],
            };
            for value in [first, second, third, import.got.unwrap_or(0), import.tlv.unwrap_or(0), selector, counts] {
                imports.extend_from_slice(&value.to_le_bytes());
            }
        }
        let mut local_got = Vec::with_capacity(self.local_got.len() * LOCAL_GOT);
        for (local, slot) in &self.local_got {
            local_got.extend_from_slice(&name(local));
            local_got.extend_from_slice(&slot.to_le_bytes());
        }
        let mut selectors = Vec::new();
        let mut objects = Vec::with_capacity(self.objects.len() * OBJECT);
        let mut atoms = Vec::new();
        let mut defs = Vec::new();
        for ((object, defined), [global, import, weak]) in self.objects.iter().zip(&defines).zip(&ranges) {
            objects.extend_from_slice(&name(&object.name));
            objects.extend_from_slice(&((atoms.len() / ATOM) as u32).to_le_bytes());
            objects.extend_from_slice(&(object.atoms.len() as u32).to_le_bytes());
            objects.extend_from_slice(global.as_flattened());
            objects.extend_from_slice(&((defs.len() / DEF) as u32).to_le_bytes());
            objects.extend_from_slice(&(defined.len() as u32).to_le_bytes());
            for index in defined {
                defs.extend_from_slice(&index.to_le_bytes());
            }
            objects.extend_from_slice(import.as_flattened());
            objects.extend_from_slice(weak.as_flattened());
            objects.extend_from_slice(&((selectors.len() / selector_refs::WIDTH) as u32).to_le_bytes());
            objects.extend_from_slice(&(object.selector_refs.len() as u32).to_le_bytes());
            selectors.extend_from_slice(object.selector_refs.encoded());
            objects.extend_from_slice(&object.commons.to_le_bytes());
            for atom in &object.atoms {
                atom.append(&mut atoms);
            }
        }
        let local_symbols = self.local_symbol_slots.encoded();
        let left_out: Vec<u8> = self.left_out_dylibs.iter().flat_map(|install| name(install)).collect();
        let optional: Vec<u8> = self.optional_dylibs.iter().flat_map(|ordinal| ordinal.to_le_bytes()).collect();
        let tables: [(&[u8], usize); TABLES] = [
            (&sections, self.sections.len()),
            (&globals, self.globals.len()),
            (&imports, self.imports.len()),
            (&local_got, self.local_got.len()),
            (&objects, self.objects.len()),
            (&atoms, atoms.len() / ATOM),
            (&refs, refs.len() / REF),
            (&defs, defs.len() / DEF),
            (&import_refs, import_refs.len() / IMPORT_REF),
            (&weak_copies, weak_copies.len() / WEAK_COPY),
            (&optional, self.optional_dylibs.len()),
            (local_symbols, self.local_symbol_slots.len()),
            (&left_out, self.left_out_dylibs.len()),
            (&selectors, selectors.len() / selector_refs::WIDTH),
        ];
        let mut out = Vec::with_capacity(
            HEADER + CHECKSUM + names.len() + tables.iter().map(|(table, _)| table.len()).sum::<usize>(),
        );
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&self.uuid);
        out.extend_from_slice(&self.strings_used.to_le_bytes());
        out.extend_from_slice(&self.object_bytes.to_le_bytes());
        out.extend_from_slice(
            &(u64::from(has_weak_import_refs)
                | (u64::from(self.has_weak_dylib_exports) << 1)
                | (u64::from(self.has_weak_exports) << 2)
                | (u64::from(has_lto_definitions) << 3)
                | (u64::from(self.has_weak_rust_dylib_exports) << 4))
                .to_le_bytes(),
        );
        let mut at = HEADER as u64;
        for (table, count) in tables {
            out.extend_from_slice(&at.to_le_bytes());
            out.extend_from_slice(&(count as u64).to_le_bytes());
            at += table.len() as u64;
        }
        out.extend_from_slice(&at.to_le_bytes());
        out.extend_from_slice(&(names.len() as u64).to_le_bytes());
        for (table, _) in tables {
            out.extend_from_slice(table);
        }
        out.extend_from_slice(&names);
        out.extend_from_slice(&checksum(par, &out));
        out
    }

    /// Replace the state at `path` atomically.
    pub fn save(&self, par: &bald_par::Par, path: &std::path::Path) -> Option<()> {
        bald_atomic_write::replace(path, &self.encode(par)).ok()
    }
}

const CHUNK: usize = 4 << 20;
type Hash = [u8; CHECKSUM];
fn hash(bytes: &[u8]) -> Hash {
    twox_hash::XxHash3_128::oneshot(bytes).to_le_bytes()
}
fn chunks(par: &bald_par::Par, bytes: &[u8]) -> Vec<Hash> {
    use rayon::prelude::*;
    par.chunks(bytes, CHUNK).map(hash).collect()
}
fn checksum(par: &bald_par::Par, bytes: &[u8]) -> Hash {
    hash(chunks(par, bytes).as_flattened())
}

/// An encoded state, read in place.
#[derive(Clone, Copy)]
pub struct StateView<'a> {
    pub uuid: [u8; 16],
    pub strings_used: u64,
    pub object_bytes: u64,
    pub has_lto_definitions: bool,
    pub has_weak_import_refs: bool,
    pub has_weak_exports: bool,
    pub has_weak_dylib_exports: bool,
    pub has_weak_rust_dylib_exports: bool,
    has_dead_import_refs: bool,
    bytes: &'a [u8],
    tables: [(&'a [u8], usize); TABLES - 1],
    selectors: selector_refs::Runs<'a>,
    names: &'a str,
}

/// A patch checks the UUID and any names it needs before publication.
/// The deferred refresh validates the entire state before keeping it.
pub struct ObjectNames<'a> {
    pub uuid: [u8; 16],
    pub names: Vec<&'a str>,
}

impl<'a> ObjectNames<'a> {
    /// Check the header and table bounds without faulting in object names.
    pub fn uuid(bytes: &[u8]) -> Option<[u8; 16]> {
        Self::tables(bytes)?;
        bytes[8..24].try_into().ok()
    }

    /// Byte offset and length of the object records to read ahead.
    pub fn records(bytes: &[u8]) -> Option<(usize, usize)> {
        let ((objects, count), _) = Self::tables(bytes)?;
        Some((objects, count * OBJECT))
    }

    /// Object names span just 1.2 MB at the end of rust-analyzer's 89 MB names table.
    pub fn names_span(bytes: &[u8]) -> Option<(usize, usize)> {
        let ((objects, count), (names, len)) = Self::tables(bytes)?;
        let records = &bytes[objects..objects + count * OBJECT];
        let (mut low, mut high) = (usize::MAX, 0);
        for record in records.as_chunks::<OBJECT>().0 {
            let start = u32_at(record, 0) as usize;
            low = low.min(start);
            high = high.max(start.checked_add(u32_at(record, 4) as usize)?);
        }
        (low < high && high <= len).then(|| (names + low, high - low))
    }

    fn tables(bytes: &[u8]) -> Option<((usize, usize), (usize, usize))> {
        if bytes.len() < HEADER + CHECKSUM || &bytes[..8] != MAGIC {
            return None;
        }
        let bytes = &bytes[..bytes.len() - CHECKSUM];
        Some((table(bytes, 4, OBJECT)?, table(bytes, TABLES, 1)?))
    }

    pub fn read(bytes: &'a [u8]) -> Option<Self> {
        let ((objects, count), (names, len)) = Self::tables(bytes)?;
        let names = &bytes[names..names + len];
        let records = &bytes[objects..objects + count * OBJECT];
        let names = (records.as_chunks::<OBJECT>().0.iter())
            .map(|record| {
                let (offset, len) = (u32_at(record, 0) as usize, u32_at(record, 4) as usize);
                std::str::from_utf8(names.get(offset..offset.checked_add(len)?)?).ok()
            })
            .collect::<Option<_>>()?;
        Some(Self { uuid: bytes[8..24].try_into().ok()?, names })
    }
}

pub struct Global<'a> {
    pub name: &'a str,
    pub addr: u64,
    pub definer: Option<NonMaxU32>,
    pub flags: u16,
}

impl<'a> StateView<'a> {
    /// `None` unless `bytes` is a complete, intact state of this version
    /// whose every run and index lies within its tables.
    pub fn parse(par: &bald_par::Par, bytes: &'a [u8]) -> Option<Self> {
        Self::checked(par, bytes).map(|(view, _)| view)
    }
    fn checked(par: &bald_par::Par, bytes: &'a [u8]) -> Option<(Self, Vec<Hash>)> {
        if bytes.len() < HEADER + CHECKSUM || &bytes[..8] != MAGIC {
            return None;
        }
        let (bytes, checksum) = bytes.split_at(bytes.len() - CHECKSUM);
        // Both read all of a state that can pass 100 MB: at once.
        let (chunks, view) = par.join(|par| chunks(par, bytes), |_| Self::tables(bytes));
        (hash(chunks.as_flattened()) == checksum).then_some((view?, chunks))
    }

    /// The two writes for a UUID-only edit. Validate every table and chunk
    /// as in `parse`, then recompute just the chunk holding the UUID.
    pub fn restamp(par: &bald_par::Par, bytes: &'a [u8], old: [u8; 16], uuid: [u8; 16]) -> Option<[(u64, Hash); 2]> {
        let (view, mut chunks) = Self::checked(par, bytes)?;
        (view.uuid == old).then_some(())?;
        let mut first = twox_hash::XxHash3_128::default();
        first.write(&view.bytes[..8]);
        first.write(&uuid);
        first.write(&view.bytes[24..CHUNK.min(view.bytes.len())]);
        chunks[0] = first.finish_128().to_le_bytes();
        Some([(8, uuid), (view.bytes.len() as u64, hash(chunks.as_flattened()))])
    }

    /// The view of `bytes`, which its checksum has yet to vouch for.
    fn tables(bytes: &'a [u8]) -> Option<Self> {
        let uuid = bytes[8..24].try_into().ok()?;
        let mut tables = [(&bytes[..0], 0); TABLES];
        // The encoder puts tables back to back. An overlapping table
        // could turn a placement edit into a change to an unrelated row.
        let mut next = HEADER;
        for (index, width) in TABLE_WIDTHS.into_iter().enumerate() {
            let (at, count) = table(bytes, index, width)?;
            (at == next).then_some(())?;
            next = at + count * width;
            tables[index] = (&bytes[at..next], count);
        }
        let (at, len) = table(bytes, TABLES, 1)?;
        let names = std::str::from_utf8(&bytes[at..at + len]).ok()?;
        let [tables @ .., (selectors, _)] = tables;
        let mut view = (at == next && at + len == bytes.len()).then_some(Self {
            bytes,
            uuid,
            strings_used: u64_at(bytes, 24),
            object_bytes: u64_at(bytes, 32),
            has_lto_definitions: u64_at(bytes, 40) & 8 != 0,
            has_weak_import_refs: u64_at(bytes, 40) & 1 != 0,
            has_weak_exports: u64_at(bytes, 40) & 4 != 0,
            has_weak_dylib_exports: u64_at(bytes, 40) & 2 != 0,
            has_weak_rust_dylib_exports: u64_at(bytes, 40) & 16 != 0,
            has_dead_import_refs: false,
            tables,
            selectors: selector_refs::Runs::parse(selectors)?,
            names,
        })?;
        let mut has_dead = false;
        let valid = view.valid(&mut has_dead);
        view.has_dead_import_refs = has_dead;
        valid.then_some(view)
    }

    /// Preserve every layout table after a proven byte-only edit, replacing
    /// the image UUID and sealing the result with a fresh checksum.
    pub fn encode_with_uuid(&self, par: &bald_par::Par, uuid: [u8; 16]) -> Vec<u8> {
        let mut bytes = self.bytes.to_vec();
        bytes[8..24].copy_from_slice(&uuid);
        bytes.extend_from_slice(&checksum(par, &bytes));
        bytes
    }

    /// Refresh placements when object membership, definition ownership and
    /// references are unchanged. Only the thunk flag may change with a move.
    pub fn encode_placements(
        &self,
        par: &bald_par::Par,
        uuid: [u8; 16],
        strings_used: u64,
        cursors: &[u64],
        globals: &[(usize, GlobalState)],
        objects: &[(usize, Vec<AtomState>)],
    ) -> Option<Vec<u8>> {
        (cursors.len() == self.section_count()).then_some(())?;
        let mut bytes = Vec::with_capacity(self.bytes.len() + CHECKSUM);
        bytes.extend_from_slice(self.bytes);
        bytes[8..24].copy_from_slice(&uuid);
        bytes[24..32].copy_from_slice(&strings_used.to_le_bytes());
        let offset = |row: &[u8]| row.as_ptr() as usize - self.bytes.as_ptr() as usize;
        for (index, cursor) in cursors.iter().enumerate() {
            let at = offset(self.record::<0>(index)) + 64;
            bytes[at..at + 8].copy_from_slice(&cursor.to_le_bytes());
        }
        for &(index, ref new) in globals {
            (index < self.global_count()).then_some(())?;
            let old = self.global_at(index);
            (old.name == new.name && old.definer == new.definer && (old.flags ^ new.flags) & !GlobalState::THUNK == 0)
                .then_some(())?;
            let at = offset(self.record::<1>(index));
            bytes[at + 8..at + 16].copy_from_slice(&new.addr.to_le_bytes());
            bytes[at + 20..at + 24].copy_from_slice(&u32::from(new.flags).to_le_bytes());
        }
        let mut run = Vec::new();
        for &(index, ref atoms) in objects {
            (index < self.object_count()).then_some(())?;
            let (start, count) = self.object_run::<8>(index);
            (count == atoms.len()).then_some(())?;
            run.clear();
            for atom in atoms {
                ((atom.out_sec as usize) < self.section_count()).then_some(())?;
                atom.append(&mut run);
            }
            let at = offset(self.tables[5].0) + start * ATOM;
            bytes[at..at + run.len()].copy_from_slice(&run);
        }
        bytes.extend_from_slice(&checksum(par, &bytes));
        Some(bytes)
    }

    /// As `encode_with_uuid`, with each object `rename` names anew: in
    /// place, so `None` where a new name's length differs.
    pub fn encode_renamed(
        &self,
        par: &bald_par::Par,
        uuid: [u8; 16],
        rename: impl Fn(&str) -> Option<String>,
    ) -> Option<Vec<u8>> {
        let mut bytes = self.bytes.to_vec();
        let names = self.names.as_ptr() as usize - self.bytes.as_ptr() as usize;
        for index in 0..self.object_count() {
            let field = self.record::<4>(index);
            let Some(new) = rename(self.name(field)) else { continue };
            let (offset, len) = (names + u32_at(field, 0) as usize, u32_at(field, 4) as usize);
            (new.len() == len).then(|| bytes[offset..offset + len].copy_from_slice(new.as_bytes()))?;
        }
        bytes[8..24].copy_from_slice(&uuid);
        bytes.extend_from_slice(&checksum(par, &bytes));
        Some(bytes)
    }

    /// Every object's runs lie within their tables, and every index and
    /// section number they hold names an entry: the accessors index freely.
    fn valid(&self, has_dead: &mut bool) -> bool {
        let count = |table: usize| self.tables[table].1;
        let within =
            |(start, len): (usize, usize), limit: usize| start.checked_add(len).is_some_and(|end| end <= limit);
        let mut atom_end = 0;
        (0..count(11)).all(|index| {
            let record = self.record::<11>(index);
            (u32_at(record, 0) as usize) < self.object_count()
                && u32_at(record, 4) != 0
                && u64_at(record, 8).checked_add(u64::from(u32_at(record, 4)) * 8).is_some()
        }) && (0..self.object_count()).all(|object| {
            let (at, len) = self.object_run::<8>(object);
            if at != atom_end || !within((at, len), count(5)) {
                return false;
            }
            atom_end = at + len;
            let row = self.record::<4>(object);
            let start = u32_at(row, 0) as usize;
            self.names.get(start..start.saturating_add(u32_at(row, 4) as usize)).is_some()
                && within(self.object_run::<16>(object), count(6))
                && within(self.object_run::<24>(object), count(7))
                && within(self.object_run::<32>(object), count(8))
                && within(self.object_run::<40>(object), count(9))
                && within(self.object_run::<48>(object), self.selectors.len())
        }) && atom_end == count(5)
            && (0..count(5)).all(|atom| (u32_at(self.record::<5>(atom), 32) as usize) < count(0))
            && (0..count(6)).all(|at| ((u32_at(self.record::<6>(at), 0) & !REF_FLAGS) as usize) < count(1))
            && (0..count(7)).all(|at| (u32_at(self.record::<7>(at), 0) as usize) < count(1))
            && (0..count(8)).all(|at| {
                let entry = self.record::<8>(at);
                *has_dead |= u32_at(entry, 4) & 2 != 0;
                (u32_at(entry, 0) as usize) < count(2)
            })
            && (0..count(9)).all(|at| ((u32_at(self.record::<9>(at), 0) & !HIDDEN_COPY) as usize) < count(1))
    }

    fn record<const TABLE: usize>(&self, index: usize) -> &'a [u8] {
        let width = const { TABLE_WIDTHS[TABLE] };
        &self.tables[TABLE].0[index * width..(index + 1) * width]
    }

    fn name_bytes(&self, field: &[u8]) -> &'a [u8] {
        let (offset, len) = (u32_at(field, 0) as usize, u32_at(field, 4) as usize);
        self.names.as_bytes().get(offset..offset + len).unwrap_or_default()
    }

    fn name(&self, field: &[u8]) -> &'a str {
        let (offset, len) = (u32_at(field, 0) as usize, u32_at(field, 4) as usize);
        self.names.get(offset..offset.saturating_add(len)).unwrap_or_default()
    }

    pub fn section_count(&self) -> usize {
        self.tables[0].1
    }

    pub fn section(&self, index: usize) -> SectionState {
        let record = self.record::<0>(index);
        let text = |range: std::ops::Range<usize>| {
            let field = &record[range];
            let len = field.iter().position(|&byte| byte == 0).unwrap_or(16);
            String::from_utf8_lossy(&field[..len]).into_owned()
        };
        SectionState {
            segname: text(0..16),
            sectname: text(16..32),
            flags: u64_at(record, 32) as u32,
            align_pow2: u32_at(record, 36),
            addr: u64_at(record, 40),
            offset: u64_at(record, 48),
            size: u64_at(record, 56),
            cursor: u64_at(record, 64),
        }
    }

    pub fn global_at(&self, index: usize) -> Global<'a> {
        let record = self.record::<1>(index);
        Global {
            name: self.name(record),
            addr: u64_at(record, 8),
            definer: NonMaxU32::new(u32_at(record, 16)),
            flags: u32_at(record, 20) as u16,
        }
    }

    pub fn global_count(&self) -> usize {
        self.tables[1].1
    }

    /// The global named `name`, by binary search.
    pub fn global(&self, name: &str) -> Option<Global<'a>> {
        self.global_index(name).map(|index| self.global_at(index))
    }

    pub fn global_index(&self, name: &str) -> Option<usize> {
        self.global_index_bytes(name.as_bytes())
    }

    pub fn global_index_bytes(&self, name: &[u8]) -> Option<usize> {
        find(self.global_count(), |i| self.name_bytes(self.record::<1>(i)).cmp(name))
    }

    /// How many objects refer to global `index`.
    pub fn users(&self, index: usize) -> u32 {
        u32_at(self.record::<1>(index), 24)
    }

    /// How many objects refer to global `index` from atoms the image kept.
    pub fn live_users(&self, index: usize) -> u32 {
        u32_at(self.record::<1>(index), 36)
    }

    /// How many objects hold a weak copy of global `index`, and how many
    /// of those copies are visible.
    pub fn weak_copy_counts(&self, index: usize) -> (u32, u32) {
        let record = self.record::<1>(index);
        (u32_at(record, 28), u32_at(record, 32))
    }

    /// The weak names object `index` holds a copy of, by global index, and
    /// whether its copy is hidden.
    pub fn weak_copies(&self, index: usize) -> impl Iterator<Item = (usize, bool)> + '_ {
        let (start, count) = self.object_run::<40>(index);
        (start..start + count).map(|at| {
            let entry = u32_at(self.record::<9>(at), 0);
            ((entry & !HIDDEN_COPY) as usize, entry & HIDDEN_COPY != 0)
        })
    }

    /// The globals object `index` defines, by index.
    pub fn defines(&self, index: usize) -> impl Iterator<Item = usize> + '_ {
        let (start, count) = self.object_run::<24>(index);
        (start..start + count).map(|at| u32_at(self.record::<7>(at), 0) as usize)
    }

    /// The globals object `index` refers to, by index, where `wanted` takes the entry.
    fn refs_where<'b>(&'b self, index: usize, wanted: impl Fn(u32) -> bool + 'b) -> impl Iterator<Item = usize> + 'b {
        let (start, count) = self.object_run::<16>(index);
        let entries = (start..start + count).map(|at| u32_at(self.record::<6>(at), 0));
        entries.filter(move |&entry| wanted(entry)).map(|entry| (entry & !REF_FLAGS) as usize)
    }

    /// The globals object `index` refers to, by index.
    pub fn refs(&self, index: usize) -> impl Iterator<Item = usize> + '_ {
        self.refs_where(index, |_| true)
    }

    /// Those of [`Self::refs`] that object `index` declares tentatively.
    pub fn tentative(&self, index: usize) -> impl Iterator<Item = usize> + '_ {
        self.refs_where(index, |entry| entry & TENTATIVE_REF != 0)
    }

    /// The globals object `index` refers to from atoms the image kept.
    pub fn live_refs(&self, index: usize) -> impl Iterator<Item = usize> + '_ {
        self.refs_where(index, |entry| entry & DEAD_REF == 0)
    }

    /// The globals only stripped atoms of object `index` refer to.
    pub fn dead_refs(&self, index: usize) -> impl Iterator<Item = usize> + '_ {
        self.refs_where(index, |entry| entry & DEAD_REF != 0)
    }

    /// Import declarations: index, weak flag, and retained-reference flag.
    pub fn import_declarations(&self, index: usize) -> impl Iterator<Item = (usize, bool, bool)> + '_ {
        let (start, count) = self.object_run::<32>(index);
        (start..start + count).map(|at| {
            let entry = self.record::<8>(at);
            let flags = u32_at(entry, 4);
            (u32_at(entry, 0) as usize, flags & 1 != 0, flags & 2 == 0)
        })
    }

    /// The imports retained atoms of object `index` reference.
    pub fn import_refs(&self, index: usize) -> impl Iterator<Item = usize> + '_ {
        self.import_declarations(index).filter_map(|(index, _, live)| live.then_some(index))
    }

    /// Import declarations with no retained relocation in this object.
    pub fn dead_import_refs(&self, index: usize) -> impl Iterator<Item = usize> + '_ {
        self.import_declarations(index)
            .take(if self.has_dead_import_refs { usize::MAX } else { 0 })
            .filter_map(|(index, _, live)| (!live).then_some(index))
    }

    /// Each import declaration, with its object-specific weak flag.
    pub fn import_ref_strengths(&self, index: usize) -> impl Iterator<Item = (usize, bool)> + '_ {
        self.import_declarations(index).map(|(index, weak, _)| (index, weak))
    }

    /// Strong declarations include dead atoms, so this can exceed live users.
    pub fn strong_import_users(&self, index: usize) -> u32 {
        (u64_at(self.record::<2>(index), 56) >> 32) as u32
    }

    /// How many objects have a retained reference to import `index`.
    pub fn import_users(&self, index: usize) -> u32 {
        u64_at(self.record::<2>(index), 56) as u32
    }

    pub fn import_index(&self, name: &str) -> Option<usize> {
        find(self.tables[2].1, |i| self.name(self.record::<2>(i)).cmp(name))
    }

    pub fn import_at(&self, index: usize) -> Import<'a> {
        let record = self.record::<2>(index);
        let stub = u64_at(record, 48);
        let kind = if stub == 0 {
            ImportKind::Ordinary {
                ordinal: u64_at(record, 8) as i64,
                weak: u64_at(record, 16) & 1 != 0,
                weak_definition: u64_at(record, 16) & 2 != 0,
                held: u64_at(record, 16) & 4 != 0,
                stub: Some(u64_at(record, 24)).filter(|&x| x != 0),
            }
        } else {
            ImportKind::Selector(objc_slots::ObjcSlot {
                stub,
                span: u64_at(record, 8),
                selref: u64_at(record, 16),
                string: u64_at(record, 24),
                users: objc_slots::Users::unpack(u64_at(record, 56)),
            })
        };
        Import {
            name: self.name(record),
            kind,
            got: Some(u64_at(record, 32)).filter(|&slot| slot != 0),
            tlv: Some(u64_at(record, 40)).filter(|&slot| slot != 0),
        }
    }

    /// Dylibs automatically made optional by the full link.
    pub fn optional_dylibs(&self) -> impl Iterator<Item = u32> + '_ {
        (0..self.tables[10].1).map(|index| u32_at(self.record::<10>(index), 0))
    }

    /// The install names of the dylibs the full link dropped as unused.
    pub fn left_out_dylibs(&self) -> impl Iterator<Item = &'a str> + '_ {
        (0..self.tables[12].1).map(|index| self.name(self.record::<12>(index)))
    }

    /// Every import, sorted by name.
    pub fn imports(&self) -> impl Iterator<Item = Import<'a>> + '_ {
        (0..self.tables[2].1).map(|index| self.import_at(index))
    }

    /// The import named `name`, by binary search.
    pub fn import(&self, name: &str) -> Option<Import<'a>> {
        self.import_index(name).map(|index| self.import_at(index))
    }

    /// Every internal name with a GOT slot, and the slot.
    pub fn local_got(&self) -> impl Iterator<Item = (&'a str, u64)> + '_ {
        (0..self.tables[3].1).map(|index| {
            let record = self.record::<3>(index);
            (self.name(record), u64_at(record, 8))
        })
    }

    pub fn encoded_local_slots(&self) -> &'a [u8] {
        self.tables[11].0
    }
    pub fn local_symbol_slots(&self) -> impl Iterator<Item = local_slots::LocalSlot> + '_ {
        (0..self.tables[11].1).flat_map(|index| {
            let record = self.record::<11>(index);
            (0..u32_at(record, 4)).map(move |cell| local_slots::LocalSlot {
                object: u32_at(record, 0),
                slot: u64_at(record, 8) + u64::from(cell) * 8,
            })
        })
    }

    pub fn objc_slots(&self) -> impl Iterator<Item = objc_slots::ObjcSlot> + '_ {
        self.imports().filter_map(|import| import.objc())
    }
    pub fn encoded_selector_refs(&self, object: usize) -> selector_refs::Runs<'a> {
        if object >= self.object_count() {
            return selector_refs::Runs::default();
        }
        let (start, len) = self.object_run::<48>(object);
        self.selectors.rows(start..start + len)
    }
    pub fn selector_refs(&self, object: usize) -> impl Iterator<Item = u64> + '_ {
        self.encoded_selector_refs(object).values()
    }

    pub fn object_count(&self) -> usize {
        self.tables[4].1
    }

    /// The active common-allocation declarations this object held.
    pub fn object_commons(&self, index: usize) -> u64 {
        u64_at(self.record::<4>(index), 56)
    }
    /// Object `index`'s name; empty for an object a patch adds.
    pub fn object_name(&self, index: usize) -> &'a str {
        if index >= self.object_count() {
            return "";
        }
        self.name(self.record::<4>(index))
    }

    /// The (start, count) run at `field` of object `index`'s record: none
    /// for an object the state does not hold.
    fn object_run<const FIELD: usize>(&self, index: usize) -> (usize, usize) {
        if index >= self.object_count() {
            return (0, 0);
        }
        let record = self.record::<4>(index);
        (u32_at(record, FIELD) as usize, u32_at(record, FIELD + 4) as usize)
    }

    pub fn atoms(&self, index: usize) -> impl Iterator<Item = AtomState> + '_ {
        let (start, count) = self.object_run::<8>(index);
        (start..start + count).map(|atom| {
            let record = self.record::<5>(atom);
            AtomState {
                key: u64_at(record, 0),
                addr: u64_at(record, 8),
                size: u64_at(record, 16),
                slot: u64_at(record, 24),
                out_sec: u32_at(record, 32),
                section_attrs: u32_at(record, 36) & !0xff,
                pinned: u32_at(record, 36) & 1 != 0,
                shared: u32_at(record, 36) & 2 != 0,
                end_label: u32_at(record, 36) & 4 != 0,
            }
        })
    }
}

/// Where the state for the relink cache at `cache` lives.
pub fn path_beside(cache: &std::path::Path) -> std::path::PathBuf {
    bald_input_cache_io::side_file(cache, ".macho-incremental")
}

/// The key of an atom: a hash of the bytes naming it.
pub fn key(name: &[u8]) -> u64 {
    // Stable across builds and hosts, unlike a seeded hasher.
    twox_hash::XxHash3_64::oneshot(name)
}
