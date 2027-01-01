pub mod keys;
pub mod slots;
use rustc_hash::{FxHashMap, FxHashSet};
/// Set in a recorded run's output index when the run holds only sections
/// whose place in their output section is their meaning (`fixed_position`).
pub const FIXED_RUN: u32 = 1 << 31;

/// How a name resolves, as the full link resolved it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resolved {
    /// A definition at `rva`, in output section `out`.
    Defined { rva: u64, out: u32 },
    /// An absolute value.
    Absolute(u64),
    /// An address outside any input section: an import slot or thunk, or a
    /// linker-made table.
    Address(u64),
    /// A name a patch's object stopped defining, which nothing else used:
    /// it no longer resolves.
    Gone,
}

pub struct OutputState {
    pub name: Vec<u8>,
    pub chars: u32,
    pub rva: u64,
    pub file_off: u64,
    pub size: u64,
    /// The bytes the file holds; the rest of `size` is zero-filled by the
    /// loader, so no initialized contribution may lie past it.
    pub raw: u64,
    /// The tail reserve, as offsets in the section: [start, end).
    pub reserve: (u64, u64),
    /// The next free offset in the reserve.
    pub cursor: u64,
}

/// A permission edit must not merge or split same-named physical outputs.
/// Compare individual owners too: another owner's flags can hide the edit
/// in the image-wide OR summary.
pub fn permission_routing_changed(outputs: &[OutputState], before: &[u64], after: &[u64]) -> bool {
    let permissions = bald_coff_types::IMAGE_SCN_MEM_READ
        | bald_coff_types::IMAGE_SCN_MEM_WRITE
        | bald_coff_types::IMAGE_SCN_MEM_EXECUTE;
    // There can be thousands of outputs: what all the flags of a name have, and what any has, by name.
    let changed = std::cell::LazyCell::new(|| {
        let mut names: FxHashMap<&[u8], (u32, u32)> = FxHashMap::default();
        for &word in after {
            if let Some(target) = outputs.get((word >> 32) as usize) {
                let (all, any) = names.entry(&target.name).or_insert((u32::MAX, 0));
                *all &= word as u32;
                *any |= word as u32;
            }
        }
        (names, after.iter().copied().collect::<FxHashSet<u64>>())
    });
    before != after
        && before.iter().filter(|old| !changed.1.contains(old)).any(|&old| {
            let Some(source) = outputs.get((old >> 32) as usize) else {
                return true;
            };
            let differ = |flags: u32| (old as u32 ^ flags) & permissions != 0;
            changed.0.get(source.name.as_slice()).is_some_and(|&(all, any)| differ(all) || differ(any))
        })
}

/// One placed input section of a hot object.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SectionState {
    /// The section's name and its COMDAT key or ordinal, stable across edits.
    pub key: Vec<u8>,
    pub out: u32,
    pub off: u64,
    pub len: u64,
    pub capacity: u64,
}

/// An external definition other objects may reference, so it keeps its address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pinned {
    /// Its name's key (`name_key`).
    pub key: u128,
    pub rva: u64,
    /// Whether a moved definition may leave a jump at `rva`, and how many
    /// bytes it has there (0 for data).
    pub thunk_room: u64,
}

/// Persist provenance alongside the existing object flags. A loose
/// object's native path may itself look like an archive display name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ObjectOrigin {
    Loose = 1,
    ArchiveMember = 2,
    /// An object between `/start-lib` and `/end-lib`, loaded as a member is.
    LazyObject = 3,
}

impl ObjectOrigin {
    pub fn of(object: &bald_coff::CoffObject<'_>) -> Self {
        match object.origin.archive_name_len() {
            0 if object.origin.extracted() => Self::LazyObject,
            0 => Self::Loose,
            _ => Self::ArchiveMember,
        }
    }

    /// Whether the link loaded it only for a name it defines.
    pub fn on_demand(self) -> bool {
        self != Self::Loose
    }

    pub fn decode(bits: usize, name: &str) -> Option<Self> {
        match bits {
            // Legacy records omitted provenance. Ambiguous names need a full link.
            0 if !name.ends_with(')') => Some(Self::Loose),
            1 => Some(Self::Loose),
            2 => Some(Self::ArchiveMember),
            3 => Some(Self::LazyObject),
            _ => None,
        }
    }
}

pub struct ObjectState {
    pub origin: ObjectOrigin,
    pub name: String,
    pub digest: [u8; 16],
    /// Fixed bindings and directives that placement cannot update.
    pub invariants: u64,
    /// Rejected COMDAT definitions whose selection must stay unchanged.
    pub discarded_comdats: u64,
    /// The COMDATs it holds that a full link selects by their contents
    /// (`contents_comdats_digest`): while they are as they were, so is
    /// every such choice, and only its other discards need a proof.
    pub contents_comdats: u64,
    pub has_directives: bool,
    /// Any private weak fallback, including a losing declaration.
    pub private_weak: bool,
    /// A bitcode input's directives, which lld-link's PDB has no module for.
    pub no_pdb_module: bool,
    pub section_flags: bald_pe_incr_section_flags::SectionFlags,
    /// Only for hot objects: a patch may lay these out again.
    pub detail: Option<ObjectDetail>,
    /// For other objects: where their contributions lie, as runs of
    /// (output section, offset, length) no other object's contribution
    /// interrupts. A patch rebuilds a detail from them (`cold`).
    pub ranges: Vec<(u32, u64, u64)>,
}

impl ObjectState {
    /// The name a patch gives the slot of an object it removed. The state
    /// file stores it as the slot's name.
    const REMOVED: &str = bald_coff_types::SyntheticObject::Removed.name();
    /// The digest of a codegen unit a patch adds, until it is recorded.
    pub const UNRECORDED: [u8; 16] = [0; 16];

    pub fn is_member(&self) -> bool {
        self.origin == ObjectOrigin::ArchiveMember
    }

    pub fn is_removed(&self) -> bool {
        self.name == Self::REMOVED
    }

    pub fn remove(&mut self) {
        self.name = Self::REMOVED.into();
        self.origin = ObjectOrigin::Loose;
    }

    pub fn is_unrecorded(&self) -> bool {
        self.digest == Self::UNRECORDED
    }
}

#[derive(Default)]
pub struct ObjectDetail {
    pub sections: Vec<SectionState>,
    pub pinned: Vec<Pinned>,
    /// The PDB type-merge state of its module (`bald_pdb_incremental`),
    /// empty without a PDB.
    pub pdb_state: Vec<u8>,
}

/// Reserve the common serialized tail from contribution counts, without
/// walking or copying section keys. Unusual long keys can grow it normally.
pub fn tail_hint(objects: &[ObjectState]) -> usize {
    512 + objects
        .iter()
        .map(|object| {
            128 + object.name.len()
                + object.section_flags.as_slice().len() * 8
                + object.detail.as_ref().map_or(object.ranges.len() * 24, |detail| {
                    detail.sections.len() * 64 + detail.pinned.len() * 32 + detail.pdb_state.len()
                })
        })
        .sum::<usize>()
}

/// Resolve an input section's `$` base through the recorded output merges.
pub fn output_named(outputs: &[OutputState], merges: &[(Vec<u8>, u32)], name: &[u8]) -> Option<u32> {
    let base = bald_coff_types::subsection::Namespace::of(name).bytes();
    if let Some((_, out)) = merges.iter().find(|(merged, _)| merged == base) {
        return Some(*out);
    }
    u32::try_from(outputs.iter().position(|o| o.name == base)?).ok()
}

/// Resolve a contribution among same-named output sections using its content
/// and memory characteristics. A unique GNU output or explicit merge retains
/// the full link's existing name mapping and destination permissions.
pub fn output_for(outputs: &[OutputState], merges: &[(Vec<u8>, u32)], name: &[u8], chars: u32) -> Option<u32> {
    let base = bald_coff_types::subsection::Namespace::of(name).bytes();
    let mut named = outputs.iter().enumerate().filter(|(_, out)| out.name == base);
    let first = named.next()?;
    if named.next().is_none() {
        return output_named(outputs, merges, name);
    }
    let mask = bald_coff_types::OUTPUT_CHARACTERISTICS_MASK;
    outputs
        .iter()
        .enumerate()
        .find(|(_, out)| out.name == base && out.rva != 0 && out.chars & mask == chars & mask)
        .and_then(|(index, _)| u32::try_from(index).ok())
        .or_else(|| merges.iter().find(|(merged, _)| merged == base).map(|(_, out)| *out))
        .or_else(|| (first.1.chars & mask == chars & mask).then(|| u32::try_from(first.0).ok()).flatten())
}

type ByName<'a, T> = FxHashMap<&'a [u8], T>;

/// [`output_for`] for the many sections of an object. A link can have thousands of
/// output sections, and to go through them all for each took longer than to link again.
pub struct Destinations<'a> {
    outputs: &'a [OutputState],
    merges: &'a [(Vec<u8>, u32)],
    /// The output sections of each name, in order, and the first merge of each,
    /// unless there are few.
    index: Option<(ByName<'a, Vec<u32>>, ByName<'a, u32>)>,
}

impl<'a> Destinations<'a> {
    pub fn new(outputs: &'a [OutputState], merges: &'a [(Vec<u8>, u32)]) -> Self {
        let index = (outputs.len() > 64).then(|| {
            let mut named: FxHashMap<&[u8], Vec<u32>> = FxHashMap::default();
            for (index, output) in (0..).zip(outputs) {
                named.entry(&output.name).or_default().push(index);
            }
            (named, merges.iter().rev().map(|(name, out)| (name.as_slice(), *out)).collect())
        });
        Self { outputs, merges, index }
    }

    pub fn output_for(&self, name: &[u8], chars: u32) -> Option<u32> {
        let Some((outputs, merges)) = &self.index else {
            return output_for(self.outputs, self.merges, name, chars);
        };
        let base = bald_coff_types::subsection::Namespace::of(name).bytes();
        let named = outputs.get(base)?;
        let merged = merges.get(base).copied();
        if let [only] = named[..] {
            return merged.or(Some(only));
        }
        let output = |out: &u32| &self.outputs[*out as usize];
        let alike = |out: &&u32| (output(out).chars ^ chars) & bald_coff_types::OUTPUT_CHARACTERISTICS_MASK == 0;
        let used = named.iter().find(|out| output(out).rva != 0 && alike(out)).copied();
        used.or(merged).or_else(|| named.first().filter(alike).copied())
    }

    /// Whether a section `name` may stay in output section `out`, where a definition of it was.
    /// One whose name the full link did not send there may not: its new name can bring other
    /// permissions, or a place between the bounds of another table. If `output_for` cannot tell
    /// (a merged name, or no same-named output with these flags), `out` must be known to take the name.
    pub fn may_stay(&self, name: &[u8], chars: u32, out: u32) -> bool {
        if let Some(named) = self.output_for(name, chars) {
            return named == out;
        }
        let base = bald_coff_types::subsection::Namespace::of(name).bytes();
        self.outputs.get(out as usize).is_some_and(|output| output.name == base)
            || self.merges.iter().any(|m| m.0 == base && m.1 == out)
    }
}

/// Local-import references use two otherwise unavailable owner words.
/// Constructors and queries share the wire encoding used by State.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalImportOwner(u32);

impl LocalImportOwner {
    pub const LOCAL: Self = Self(u32::MAX);
    pub const IGNORED: Self = Self(u32::MAX - 1);

    #[inline]
    pub fn object(oi: usize) -> Option<Self> {
        (oi < Self::IGNORED.0 as usize).then_some(Self(oi as u32))
    }
    #[inline]
    pub fn row(self, key: u128) -> (u128, u32) {
        (key, self.0)
    }
    #[inline]
    pub fn is_local(rows: &[(u128, u32)], key: u128) -> bool {
        rows.binary_search(&Self::LOCAL.row(key)).is_ok()
    }
    #[inline]
    pub fn warns(rows: &[(u128, u32)], key: u128, oi: usize) -> bool {
        Self::is_local(rows, key)
            && rows.binary_search(&Self::IGNORED.row(key)).is_err()
            && Self::object(oi).is_none_or(|owner| rows.binary_search(&owner.row(key)).is_err())
    }
}

#[test]
fn a_section_stays_only_where_its_name_goes() {
    let output = |name: &[u8], chars| OutputState {
        name: name.to_vec(),
        chars,
        rva: 0x1000,
        file_off: 0x400,
        size: 16,
        raw: 512,
        reserve: (0, 0),
        cursor: 0,
    };
    const DATA: u32 = 0xC000_0040;
    const READ_ONLY: u32 = 0x4000_0040;
    let outputs = [output(b".data", DATA), output(b".mine", DATA), output(b".mine", READ_ONLY)];
    let merges = [(b".merged".to_vec(), 0)];
    let stays = |name: &[u8], chars, out| Destinations::new(&outputs, &merges).may_stay(name, chars, out);
    assert!(stays(b".data$a", DATA, 0) && !stays(b".data", DATA, 1));
    assert!(!stays(b".other", DATA, 0), "the image has no such section");
    assert!(stays(b".merged", DATA, 0) && !stays(b".merged", DATA, 1));
    assert!(stays(b".mine", READ_ONLY, 2) && !stays(b".mine", READ_ONLY, 1));
}

#[test]
fn an_index_sends_sections_where_a_scan_does() {
    let mut outputs: Vec<_> = (0..90)
        .map(|index| OutputState {
            name: format!("s{}", index % 40).into(),
            chars: [0xC000_0040, 0x4000_0040, 0x6000_0020][index / 7 % 3],
            rva: if index % 11 == 0 { 0 } else { 0x1000 * (index as u64 + 1) },
            file_off: 0,
            size: 16,
            raw: 512,
            reserve: (0, 0),
            cursor: 0,
        })
        .collect();
    outputs[3].name = b"alone".to_vec();
    let merges = [("s4", 7), ("alone", 8), ("s4", 9), ("other", 2)].map(|(name, out)| (name.into(), out));
    let index = Destinations::new(&outputs, &merges);
    assert!(index.index.is_some());
    for name in (0..42).map(|n| format!("s{n}")).chain(["alone", "alone$x", "other"].map(String::from)) {
        for chars in [0xC000_0040, 0x4000_0040, 0x6000_0020] {
            let name = name.as_bytes();
            assert_eq!(index.output_for(name, chars), output_for(&outputs, &merges, name, chars));
        }
    }
}

#[test]
fn local_warning_owners_do_not_alias_policy_markers() {
    type Owner = LocalImportOwner;
    assert_eq!(Owner::object(u32::MAX as usize), None);
    assert_eq!(Owner::object((u32::MAX - 1) as usize), None);
    let oi = (u32::MAX - 2) as usize;
    let rows = [Owner::object(oi).unwrap().row(1), Owner::LOCAL.row(1), Owner::IGNORED.row(2), Owner::LOCAL.row(2)];
    assert!(!Owner::warns(&rows, 1, oi));
    assert!(Owner::warns(&rows, 1, 0));
    assert!(!Owner::warns(&rows, 2, 0));
    assert!(!Owner::warns(&rows, 3, 0));
}
