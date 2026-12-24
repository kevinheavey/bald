use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_codec::{Cursor, write_usize};
use std::collections::{BTreeMap, BTreeSet};
pub mod order;
mod owners;
mod seeds;
mod updates;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Unknown,
    Selection,
    /// A definition that the debug records of another object's weak one,
    /// which it overrides, describe instead.
    Described,
    /// An unresolved fallback declaration carries no selected address user.
    Conditional,
    Required,
    Entry,
    Export(u32),
    Pointer(u32),
    Alias(u128),
    PrivateSection {
        owner: u32,
        section: u128,
    },
    BoundarySource {
        owner: u32,
        section: u128,
        symbol: Option<u32>,
    },
    Topology {
        owner: u32,
        output: u16,
        alignment: u32,
        shape: u128,
    },
    TopologyOutput {
        output: u32,
        alignment: u32,
    },
    SectionBoundary {
        owner: u32,
        section: u128,
        symbol: Option<u32>,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Root {
    pub key: u128,
    pub action: Action,
}
#[derive(Clone, Debug)]
enum Bytes<'a> {
    Owned(Box<[u8]>),
    Borrowed(&'a [u8]),
}
#[derive(Clone, Debug, Default)]
pub struct Roots<'a> {
    pub selection_order: Option<Box<order::Order>>,
    /// Transient authenticated numeric uses for managed weak bindings. Archive
    /// declarations retain their separate selection dependencies. Never encoded.
    pub numeric_users: Option<Box<BTreeMap<u128, Vec<u32>>>>,
    rows: Bytes<'a>,
    aliases: Bytes<'a>,
    private: Bytes<'a>,
    sources: Bytes<'a>,
    suppressed: BTreeSet<u128>,
    boundaries: BTreeMap<u128, (u32, u32)>,
    private_sizes: BTreeMap<u128, u32>,
    initial_boundaries: Bytes<'a>,
    initial_sizes: Bytes<'a>,
}
impl Bytes<'_> {
    fn slice(&self) -> &[u8] {
        match self {
            Self::Owned(b) => b,
            Self::Borrowed(b) => b,
        }
    }
}
impl Default for Bytes<'_> {
    fn default() -> Self {
        Self::Borrowed(&[])
    }
}
fn key(row: &[u8]) -> u128 {
    u128::from_le_bytes(row[..16].try_into().unwrap())
}
fn index(row: &[u8; 20]) -> u32 {
    Le::get_at::<u32>(row, 16)
}
/// Wire tags shared by the borrowed decoder and the directory counts.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq)]
enum Tag {
    Unknown = 0,
    Selection = 1,
    Entry = 2,
    Export = 3,
    Pointer = 4,
    Alias = 5,
    Required = 6,
    PrivateSection = 7,
    BoundarySource = 8,
    SectionBoundary = 9,
    Topology = 10,
    TopologyOutput = 11,
    Conditional = 12,
    Described = 13,
}

impl Tag {
    #[inline]
    fn read(byte: u8) -> Option<Self> {
        Some(match byte {
            0 => Self::Unknown,
            1 => Self::Selection,
            2 => Self::Entry,
            3 => Self::Export,
            4 => Self::Pointer,
            5 => Self::Alias,
            6 => Self::Required,
            7 => Self::PrivateSection,
            8 => Self::BoundarySource,
            9 => Self::SectionBoundary,
            10 => Self::Topology,
            11 => Self::TopologyOutput,
            12 => Self::Conditional,
            13 => Self::Described,
            _ => return None,
        })
    }
    #[inline]
    fn checked(row: &[u8; 40]) -> Option<Self> {
        let tag = Self::read(row[16])?;
        let value = u128::from_le_bytes(row[24..40].try_into().unwrap());
        let reserved = || row[17..24] == [0; 7];
        let valid = match tag {
            Self::Unknown | Self::Selection | Self::Entry | Self::Required | Self::Conditional | Self::Described => {
                reserved() && value == 0
            }
            Self::Export | Self::Pointer => reserved() && value <= u128::from(u32::MAX),
            Self::Alias => reserved(),
            Self::PrivateSection => row[21..24] == [0; 3],
            Self::Topology => row[23] < 32,
            Self::TopologyOutput => reserved() && value >> 64 == 0 && ((value >> 32) as u32).is_power_of_two(),
            Self::SectionBoundary | Self::BoundarySource => true,
        };
        valid.then_some(tag)
    }
}
// Only the validated root table can supply an action row.
mod actions {
    use super::{Action, ByteOrder, Le, Root, Roots, Tag, key, owners};
    struct Row<'a>(&'a [u8; 40]);
    impl Row<'_> {
        fn decode(self) -> Root {
            let row = self.0;
            let value = u128::from_le_bytes(row[24..40].try_into().unwrap());
            Root {
                key: key(row),
                action: match Tag::read(row[16]).expect("validated PE root action") {
                    Tag::Unknown => Action::Unknown,
                    Tag::Selection => Action::Selection,
                    Tag::Conditional => Action::Conditional,
                    Tag::Described => Action::Described,
                    Tag::Entry => Action::Entry,
                    Tag::Export => Action::Export(value as u32),
                    Tag::Pointer => Action::Pointer(value as u32),
                    Tag::Alias => Action::Alias(value),
                    Tag::Required => Action::Required,
                    Tag::PrivateSection => Action::PrivateSection { owner: owners::owner(row), section: value },
                    Tag::Topology => Action::Topology {
                        owner: owners::owner(row),
                        output: Le::get_at::<u16>(row, 21),
                        alignment: 1u32 << row[23],
                        shape: value,
                    },
                    Tag::TopologyOutput => {
                        Action::TopologyOutput { output: value as u32, alignment: (value >> 32) as u32 }
                    }
                    Tag::SectionBoundary => Action::SectionBoundary {
                        owner: owners::owner(row),
                        section: value,
                        symbol: owners::symbol(row),
                    },
                    Tag::BoundarySource => Action::BoundarySource {
                        owner: owners::owner(row),
                        section: value,
                        symbol: owners::symbol(row),
                    },
                },
            }
        }
    }
    impl Roots<'_> {
        pub(super) fn at(&self, index: usize) -> Root {
            Row(&self.bytes().as_chunks::<40>().0[index]).decode()
        }
        pub fn all(&self) -> impl Iterator<Item = Root> + '_ {
            self.bytes().as_chunks::<40>().0.iter().map(|row| Row(row).decode())
        }
        pub fn for_key(&self, wanted: u128) -> impl Iterator<Item = Root> + '_ {
            let rows = self.bytes().as_chunks::<40>().0;
            let start = rows.partition_point(|r| key(r) < wanted);
            rows[start..].iter().take_while(move |r| key(*r) == wanted).map(|r| Row(r).decode())
        }
    }
}
impl Roots<'static> {
    pub fn record(roots: impl Iterator<Item = Root>) -> Self {
        Self::record_seeded(roots, [], [])
    }

    /// Only a new record can install immutable defaults. Parsed roots carry
    /// subsequent changes separately, in the updates stream.
    ///
    /// ```compile_fail,E0599
    /// use bald_pe_incr_roots::Roots;
    /// fn reseal(cursor: &mut bald_cache_codec::Cursor<'_>) {
    ///     Roots::parse(cursor).unwrap().seal();
    /// }
    /// ```
    #[expect(clippy::wildcard_enum_match_arm)]
    pub fn record_seeded(
        roots: impl Iterator<Item = Root>,
        sizes: impl IntoIterator<Item = (u128, u32)>,
        boundaries: impl IntoIterator<Item = (u128, u32, u32)>,
    ) -> Self {
        let mut rows: Vec<[u8; 40]> = roots
            .map(|r| {
                let (tag, value) = match r.action {
                    Action::Unknown => (Tag::Unknown, 0),
                    Action::Selection => (Tag::Selection, 0),
                    Action::Conditional => (Tag::Conditional, 0),
                    Action::Described => (Tag::Described, 0),
                    Action::Required => (Tag::Required, 0),
                    Action::Entry => (Tag::Entry, 0),
                    Action::Export(rva) => (Tag::Export, u128::from(rva)),
                    Action::Pointer(rva) => (Tag::Pointer, u128::from(rva)),
                    Action::Alias(target) => (Tag::Alias, target),
                    Action::PrivateSection { section, .. } => (Tag::PrivateSection, section),
                    Action::Topology { shape, .. } => (Tag::Topology, shape),
                    Action::TopologyOutput { output, alignment } => {
                        (Tag::TopologyOutput, u128::from(output) | (u128::from(alignment) << 32))
                    }
                    Action::BoundarySource { section, .. } => (Tag::BoundarySource, section),
                    Action::SectionBoundary { section, .. } => (Tag::SectionBoundary, section),
                };
                let mut row = [0; 40];
                row[..16].copy_from_slice(&r.key.to_le_bytes());
                row[16] = tag as u8;
                row[24..].copy_from_slice(&value.to_le_bytes());
                match r.action {
                    Action::PrivateSection { owner, .. }
                    | Action::BoundarySource { owner, .. }
                    | Action::SectionBoundary { owner, .. }
                    | Action::Topology { owner, .. } => Le::put_at::<u32>(&mut row, 17, owner),
                    _ => {}
                }
                if let Action::BoundarySource { symbol, .. } | Action::SectionBoundary { symbol, .. } = r.action
                    && let Some(index) = symbol.filter(|&i| i < 0xffffff)
                {
                    row[21..24].copy_from_slice(&(index + 1).to_le_bytes()[..3]);
                }
                if let Action::Topology { output, alignment, .. } = r.action {
                    assert!(alignment.is_power_of_two());
                    Le::put_at::<u16>(&mut row, 21, output);
                    row[23] = alignment.trailing_zeros() as u8;
                }
                row
            })
            .collect();
        rows.sort_unstable_by(|a, b| key(a).cmp(&key(b)).then_with(|| a[16..].cmp(&b[16..])));
        rows.dedup();
        let mut aliases: Vec<[u8; 20]> = rows
            .iter()
            .enumerate()
            .filter_map(|(i, row)| {
                if row[16] != Tag::Alias as u8 {
                    return None;
                }
                let mut entry = [0; 20];
                entry[..16].copy_from_slice(&row[24..40]);
                entry[16..].copy_from_slice(&u32::try_from(i).expect("PE root index fits u32").to_le_bytes());
                Some(entry)
            })
            .collect();
        aliases.sort_unstable_by_key(|row| (key(row), index(row)));
        let private = owners::record::<7>(&rows);
        let sources = owners::record::<8>(&rows);
        let mut initial_boundaries = seeds::zeros::<{ seeds::BOUNDARY_WIDTH }>(&rows, |tag| matches!(tag, 8 | 9));
        let mut initial_sizes = seeds::zeros::<{ seeds::SIZE_WIDTH }>(&rows, |tag| tag == 7);
        for (key, size) in sizes {
            for row in seeds::matching::<{ seeds::SIZE_WIDTH }>(&mut initial_sizes, key) {
                Le::put_at::<u32>(row, 16, size);
            }
        }
        for (key, symbol, offset) in boundaries {
            for row in seeds::matching::<{ seeds::BOUNDARY_WIDTH }>(&mut initial_boundaries, key) {
                Le::put_at::<u32>(row, 16, symbol);
                Le::put_at::<u32>(row, 20, offset);
            }
        }
        Self {
            initial_boundaries: Bytes::Owned(initial_boundaries),
            initial_sizes: Bytes::Owned(initial_sizes),
            private_sizes: BTreeMap::new(),
            private: Bytes::Owned(private),
            sources: Bytes::Owned(sources),
            suppressed: BTreeSet::new(),
            numeric_users: None,
            selection_order: None,
            boundaries: BTreeMap::new(),
            rows: Bytes::Owned(rows.into_iter().flatten().collect()),
            aliases: Bytes::Owned(aliases.into_iter().flatten().collect()),
        }
    }
}
impl<'a> Roots<'a> {
    fn bytes(&self) -> &[u8] {
        match &self.rows {
            Bytes::Owned(b) => b,
            Bytes::Borrowed(b) => b,
        }
    }
    fn aliases(&self) -> &[u8] {
        match &self.aliases {
            Bytes::Owned(b) => b,
            Bytes::Borrowed(b) => b,
        }
    }
    pub fn parse(c: &mut Cursor<'a>) -> Option<Self> {
        let count = c.count::<40>()?;
        let bytes = c.take(count.checked_mul(40)?)?;
        let mut previous = None;
        let mut counts = [0usize; 14];
        let mut alias_source = None;
        for row in bytes.as_chunks::<40>().0 {
            let tag = Tag::checked(row)?;
            counts[tag as usize] += 1;
            if tag == Tag::Alias {
                if alias_source == Some(key(row)) {
                    return None;
                }
                alias_source = Some(key(row));
            }
            let current = (key(row), &row[16..]);
            if previous.is_some_and(|old| old >= current) {
                return None;
            }
            previous = Some(current);
        }
        let alias_count = counts[Tag::Alias as usize];
        let count = if alias_count == 0 { 0 } else { c.count::<20>()? };
        if count != alias_count {
            return None;
        }
        let aliases = c.take(count.checked_mul(20)?)?;
        let mut previous = None;
        for row in aliases.as_chunks::<20>().0 {
            let i = index(row) as usize;
            let source = bytes.as_chunks::<40>().0.get(i)?;
            let current = (key(row), i);
            if source[16] != Tag::Alias as u8
                || source[24..40] != row[..16]
                || previous.is_some_and(|old| old >= current)
            {
                return None;
            }
            previous = Some(current);
        }
        let boundaries = counts[Tag::BoundarySource as usize] + counts[Tag::SectionBoundary as usize];
        let private = owners::parse::<7>(c, bytes, counts[Tag::PrivateSection as usize])?;
        let sources = owners::parse::<8>(c, bytes, boundaries + counts[Tag::Topology as usize])?;
        let initial_boundaries =
            seeds::parse::<{ seeds::BOUNDARY_WIDTH }>(c, bytes, boundaries, |tag| matches!(tag, 8 | 9))?;
        let initial_sizes =
            seeds::parse::<{ seeds::SIZE_WIDTH }>(c, bytes, counts[Tag::PrivateSection as usize], |tag| tag == 7)?;
        Some(Self {
            initial_boundaries: Bytes::Borrowed(initial_boundaries),
            initial_sizes: Bytes::Borrowed(initial_sizes),
            private: Bytes::Borrowed(private),
            sources: Bytes::Borrowed(sources),
            suppressed: BTreeSet::new(),
            numeric_users: None,
            selection_order: None,
            boundaries: BTreeMap::new(),
            private_sizes: BTreeMap::new(),
            rows: Bytes::Borrowed(bytes),
            aliases: Bytes::Borrowed(aliases),
        })
    }
    pub fn is_empty(&self) -> bool {
        self.bytes().is_empty() && self.selection_order.is_none()
    }
    pub fn encode(&self, out: &mut Vec<u8>) {
        write_usize(out, self.bytes().len() / 40);
        out.extend_from_slice(self.bytes());
        if self.has_aliases() {
            write_usize(out, self.aliases().len() / 20);
            out.extend_from_slice(self.aliases());
        }
        for directory in [&self.private, &self.sources] {
            let bytes = directory.slice();
            if !bytes.is_empty() {
                write_usize(out, bytes.len() / 8);
                out.extend_from_slice(bytes);
            }
        }
        for (seed, width) in [(&self.initial_boundaries, 24), (&self.initial_sizes, 20)] {
            if !seed.slice().is_empty() {
                write_usize(out, seed.slice().len() / width);
                out.extend_from_slice(seed.slice());
            }
        }
        if let Some(order) = &self.selection_order {
            order.write(out);
        }
    }
    #[inline]
    pub fn has_aliases(&self) -> bool {
        !self.aliases().is_empty()
    }
    pub fn alias_keys(&self) -> impl Iterator<Item = u128> + '_ {
        self.aliases()
            .as_chunks::<20>()
            .0
            .iter()
            .map(|row| self.at(index(row) as usize).key)
            .filter(|key| !self.suppressed.contains(key))
    }
    pub fn aliases_for(&self, wanted: u128) -> impl Iterator<Item = Root> + '_ {
        let rows = self.aliases().as_chunks::<20>().0;
        let start = rows.partition_point(|row| key(row) < wanted);
        rows[start..]
            .iter()
            .take_while(move |row| key(*row) == wanted)
            .map(move |row| self.at(index(row) as usize))
            .filter(|root| !self.suppressed.contains(&root.key))
    }
    pub fn owned_boundary(&self, key: u128) -> bool {
        self.for_key(key).any(|r| matches!(r.action, Action::SectionBoundary { .. }))
    }
    pub fn supplies_entry(&self, key: u128) -> bool {
        let is_entry = |name| self.for_key(name).any(|root| root.action == Action::Entry);
        is_entry(key) || self.aliases_for(key).any(|alias| is_entry(alias.key))
    }
    /// A concrete address cell can keep using an existing short entry thunk.
    #[inline]
    pub fn address_cell(&self, wanted: u128) -> bool {
        let rows = self.bytes().as_chunks::<40>().0;
        let start = rows.partition_point(|row| key(row) < wanted);
        rows[start..].iter().take_while(|row| key(*row) == wanted).any(|row| matches!(row[16], 2..=4))
    }
    /// Image fields and required names need replay only if their value changes.
    #[inline(always)]
    pub fn value_cell(&self, wanted: u128) -> bool {
        let rows = self.bytes().as_chunks::<40>().0;
        let start = rows.partition_point(|row| key(row) < wanted);
        rows[start..].iter().take_while(|row| key(*row) == wanted).any(|row| matches!(row[16], 2..=4 | 6))
    }
    pub fn described(&self, key: u128) -> bool {
        self.for_key(key).any(|root| root.action == Action::Described)
    }
    pub fn covered(&self, key: u128) -> bool {
        let mut rows = self.for_key(key);
        let first = rows.next();
        first.map_or_else(
            || self.numeric_users.as_ref().is_some_and(|users| users.contains_key(&key)),
            |root| root.action != Action::Unknown,
        ) && rows.all(|r| r.action != Action::Unknown)
    }
}
