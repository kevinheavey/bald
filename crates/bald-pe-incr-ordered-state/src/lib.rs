use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_codec::{Cursor, write_blob, write_usize};
use std::sync::Arc;

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedGroup {
    Tls = 0,
    Callbacks = 1,
}
pub const TLS: OrderedGroup = OrderedGroup::Tls;
pub const CALLBACKS: OrderedGroup = OrderedGroup::Callbacks;
impl OrderedGroup {
    pub const ALL: [Self; 2] = [TLS, CALLBACKS];
    pub fn index(self) -> usize {
        self as usize
    }
    pub fn bit(self) -> u8 {
        1 << self.index()
    }
}
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ActiveGroups(u8);
impl ActiveGroups {
    pub fn from_mask(mask: u8) -> Option<Self> {
        (mask <= 3).then_some(Self(mask))
    }
    fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }
    pub fn insert(&mut self, group: OrderedGroup) {
        self.0 |= group.bit();
    }
    pub fn contains(self, group: OrderedGroup) -> bool {
        self.0 & group.bit() != 0
    }
    pub fn tls(self) -> bool {
        self.contains(TLS)
    }
    pub fn callbacks_only(self) -> bool {
        self.0 == CALLBACKS.bit()
    }
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
    pub fn mask(self) -> u8 {
        self.0
    }
}

const MAGIC: &[u8; 8] = b"BPEORDRE";

pub fn group(name: &[u8]) -> Option<OrderedGroup> {
    if bald_coff_types::section_family::is_tls(name) {
        Some(TLS)
    } else if bald_coff_types::section_family::is_crt_table(name) {
        // Reflow the complete CRT table, including its begin/end sentinels.
        Some(CALLBACKS)
    } else if name.contains(&b'$') {
        Some(CALLBACKS)
    } else {
        None
    }
}

/// A complete table namespace, independent of its subsection suffix.
pub fn namespace(name: &[u8]) -> &[u8] {
    bald_coff_types::subsection::Namespace::of(name).bytes()
}
pub fn tracked_group(name: &[u8], registries: &[Vec<u8>]) -> Option<OrderedGroup> {
    if bald_coff_types::section_family::is_tls(name) {
        return Some(TLS);
    }
    if bald_coff_types::section_family::is_crt_table(name) {
        return Some(CALLBACKS);
    }
    let group = bald_coff_types::subsection::SubsectionName::parse(name)?.namespace();
    registries.binary_search_by(|n| n.as_slice().cmp(group.bytes())).ok().map(|_| CALLBACKS)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row<D = OrderedDefinitions> {
    pub owner: u32,
    pub ordinal: u32,
    pub output: u32,
    pub alignment: u32,
    pub offset: u64,
    pub len: u64,
    pub key: Vec<u8>,
    pub name: Vec<u8>,
    pub definitions: D,
}

/// Construction collects definitions in symbol order. Only finished rows
/// enter the proof or the placement overlay.
pub type PendingRow = Row<Vec<(u128, u32)>>;
impl PendingRow {
    pub fn finish(self) -> Row {
        let Self { owner, ordinal, output, alignment, offset, len, key, name, definitions } = self;
        Row { owner, ordinal, output, alignment, offset, len, key, name, definitions: definitions.into() }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OrderedDefinitions(Vec<(u128, u32)>);
impl OrderedDefinitions {
    fn checked(definitions: Vec<(u128, u32)>) -> Option<Self> {
        definitions.windows(2).all(|w| w[0].0 < w[1].0).then_some(Self(definitions))
    }
}
impl From<Vec<(u128, u32)>> for OrderedDefinitions {
    fn from(mut definitions: Vec<(u128, u32)>) -> Self {
        definitions.sort_unstable_by_key(|d| d.0);
        definitions.dedup_by_key(|d| d.0);
        Self(definitions)
    }
}
impl FromIterator<(u128, u32)> for OrderedDefinitions {
    fn from_iter<I: IntoIterator<Item = (u128, u32)>>(items: I) -> Self {
        Vec::from_iter(items).into()
    }
}
impl std::ops::Deref for OrderedDefinitions {
    type Target = [(u128, u32)];
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonEmptyGroups(ActiveGroups);
impl NonEmptyGroups {
    pub fn insert(&mut self, group: OrderedGroup) {
        self.0.insert(group);
    }
    pub fn new(groups: ActiveGroups) -> Option<Self> {
        (!groups.is_empty()).then_some(Self(groups))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owner<G = ActiveGroups> {
    pub id: u32,
    pub groups: G,
    pub shapes: [[u8; 16]; 2],
}

impl Owner {
    pub fn base(self) -> Option<Owner<NonEmptyGroups>> {
        Some(Owner { id: self.id, groups: NonEmptyGroups::new(self.groups)?, shapes: self.shapes })
    }
}

fn directory_header(row: &[u8; 72]) -> Option<(u32, NonEmptyGroups)> {
    let id = u32::from_le_bytes(row[..4].try_into().ok()?);
    // Read the mask and all three reserved zero bytes together.
    let mask = Le::get_at::<u32>(row, 4);
    if id == u32::MAX || !(1..=3).contains(&mask) {
        return None;
    }
    let groups = NonEmptyGroups(ActiveGroups(mask as u8));
    Some((id, groups))
}
fn directory_owner(row: &[u8; 72]) -> Option<Owner> {
    let (id, groups) = directory_header(row)?;
    Some(Owner { id, groups: groups.0, shapes: [row[8..24].try_into().ok()?, row[24..40].try_into().ok()?] })
}

#[derive(Clone, Debug)]
enum Bytes<'a> {
    // Keep the encoder's allocation when sharing a large proof.
    Shared(Arc<Vec<u8>>),
    Borrowed(&'a [u8]),
}
#[derive(Clone, Debug)]
pub struct Proof<'a>(Bytes<'a>);
impl Default for Proof<'_> {
    fn default() -> Self {
        Self(Bytes::Borrowed(&[]))
    }
}
fn hash(bytes: &[u8]) -> [u8; 16] {
    twox_hash::XxHash3_128::oneshot(bytes).to_le_bytes()
}
pub struct OrderedOwners<'a>(&'a [Owner<NonEmptyGroups>]);
impl<'a> OrderedOwners<'a> {
    pub fn checked(rows: &'a [Owner<NonEmptyGroups>]) -> Option<Self> {
        if rows.last().is_some_and(|r| r.id == u32::MAX) || rows.windows(2).any(|w| w[0].id >= w[1].id) {
            return None;
        }
        Some(Self(rows))
    }
}

/// A single owner's contribution to one group, ready to concatenate.
/// The collecting worker can release the rows and their strings here.
pub struct OwnerBlock {
    owner: u32,
    group: OrderedGroup,
    bytes: Vec<u8>,
}
impl OwnerBlock {
    pub fn record<'a>(id: OrderedGroup, owner: u32, rows: impl ExactSizeIterator<Item = &'a Row> + Clone) -> Self {
        assert!(rows.len() != 0 && rows.clone().all(|row| row.owner == owner && group(&row.name) == Some(id)));
        let mut bytes = vec![0; 16];
        let data = encode_rows(rows, &mut bytes);
        let digest = hash(&bytes[data..]);
        bytes[..16].copy_from_slice(&digest);
        Self { owner, group: id, bytes }
    }
}

impl Proof<'static> {
    pub fn record(groups: [&[Row]; 2], owners: OrderedOwners<'_>) -> Self {
        let mut blocks = Vec::new();
        for id in OrderedGroup::ALL {
            let mut by_owner = std::collections::BTreeMap::<u32, Vec<&Row>>::new();
            for row in groups[id.index()] {
                by_owner.entry(row.owner).or_default().push(row);
            }
            for (owner, rows) in by_owner {
                blocks.push(OwnerBlock::record(id, owner, rows.iter().copied()));
            }
        }
        Self::from_blocks(blocks, owners)
    }

    /// Assemble the same directory and data as `record` after workers
    /// independently encoded the nonempty blocks in any order.
    pub fn from_blocks(mut blocks: Vec<OwnerBlock>, OrderedOwners(owners): OrderedOwners<'_>) -> Self {
        if blocks.is_empty() && owners.is_empty() {
            return Self::default();
        }
        blocks.sort_unstable_by_key(|b| (b.group.index(), b.owner));
        let mut offsets: [std::collections::BTreeMap<u32, (u64, u64)>; 2] = std::array::from_fn(|_| Default::default());
        let mut sizes = [0usize; 2];
        for block in &blocks {
            let index = block.group.index();
            let span = (sizes[index] as u64, block.bytes.len() as u64);
            assert!(offsets[index].insert(block.owner, span).is_none());
            sizes[index] += block.bytes.len();
        }
        let directory = owners.len() * 72;
        let mut bytes = Vec::with_capacity(16 + directory + 48 + sizes.iter().sum::<usize>());
        bytes.extend_from_slice(MAGIC);
        write_usize(&mut bytes, directory);
        for owner in owners {
            bytes.extend_from_slice(&owner.id.to_le_bytes());
            bytes.extend_from_slice(&[owner.groups.0.mask(), 0, 0, 0]);
            for shape in owner.shapes {
                bytes.extend_from_slice(&shape);
            }
            for entries in &offsets {
                let (at, len) = entries.get(&owner.id).copied().unwrap_or_default();
                bytes.extend_from_slice(&at.to_le_bytes());
                bytes.extend_from_slice(&len.to_le_bytes());
            }
        }
        for id in OrderedGroup::ALL {
            let start = bytes.len();
            bytes.extend_from_slice(&[0; 16]);
            write_usize(&mut bytes, sizes[id.index()]);
            for block in blocks.iter().filter(|b| b.group == id) {
                bytes.extend_from_slice(&block.bytes);
            }
            let digest = hash(&bytes[start + 24..]);
            bytes[start..start + 16].copy_from_slice(&digest);
        }
        Self(Bytes::Shared(Arc::new(bytes)))
    }
}
impl<'a> Proof<'a> {
    /// Validate only the fixed directory here. Ordinary edits never decode or
    /// hash unrelated ordered contributions; their bytes stay borrowed.
    pub fn borrowed(bytes: &'a [u8]) -> Option<Self> {
        if !bytes.is_empty() {
            let mut c = Cursor::new(bytes.strip_prefix(MAGIC)?);
            if !c.blob()?.len().is_multiple_of(72) {
                return None;
            }
            for _ in 0..2 {
                c.array::<16>()?;
                c.blob()?;
            }
            if !c.is_done() {
                return None;
            }
        }
        Some(Self(Bytes::Borrowed(bytes)))
    }
    pub fn bytes(&self) -> &[u8] {
        match &self.0 {
            Bytes::Shared(bytes) => bytes,
            Bytes::Borrowed(bytes) => bytes,
        }
    }
    pub fn owner(&self, wanted: u32) -> Option<Option<Owner>> {
        if self.bytes().is_empty() {
            return Some(None);
        }
        let mut c = Cursor::new(self.bytes().strip_prefix(MAGIC)?);
        let directory = c.blob()?;
        let rows = directory.as_chunks::<72>().0;
        let at = rows.partition_point(|row| Le::get_at::<u32>(row, 0) < wanted);
        let Some(row) = rows.get(at) else {
            return Some(None);
        };
        let id = u32::from_le_bytes(row[..4].try_into().ok()?);
        if id != wanted {
            return Some(None);
        }
        Some(Some(directory_owner(row)?))
    }
    /// ```compile_fail
    /// use bald_pe_incr_ordered_state::{Proof, CALLBACKS};
    /// Proof::default().rows(CALLBACKS.bit());
    /// ```
    pub fn rows(&self, wanted: OrderedGroup) -> Option<Vec<Row>> {
        if self.bytes().is_empty() {
            return Some(Vec::new());
        }
        let mut c = Cursor::new(self.bytes().strip_prefix(MAGIC)?);
        c.blob()?;
        for id in OrderedGroup::ALL {
            let expected = c.array::<16>()?;
            let data = c.blob()?;
            if id == wanted {
                if hash(data) != expected {
                    return None;
                }
                let mut c = Cursor::new(data);
                let mut rows = Vec::new();
                while !c.is_done() {
                    let expected = c.array::<16>()?;
                    let data = c.blob()?;
                    if hash(data) != expected {
                        return None;
                    }
                    rows.extend(decode_rows(data, id)?);
                }
                return Some(rows);
            }
        }
        None
    }
}

pub fn encode_row(row: &Row, bytes: &mut Vec<u8>) {
    for value in [row.owner, row.ordinal, row.output, row.alignment] {
        bytes.extend_from_slice(&value.to_le_bytes());
    }
    bytes.extend_from_slice(&row.offset.to_le_bytes());
    bytes.extend_from_slice(&row.len.to_le_bytes());
    write_blob(bytes, &row.key);
    write_blob(bytes, &row.name);
    write_usize(bytes, row.definitions.len());
    for (key, value) in row.definitions.iter() {
        bytes.extend_from_slice(&key.to_le_bytes());
        bytes.extend_from_slice(&value.to_le_bytes());
    }
}
// Append a counted row blob and fill its byte length once the rows are encoded.
fn encode_rows<'a>(rows: impl ExactSizeIterator<Item = &'a Row> + Clone, bytes: &mut Vec<u8>) -> usize {
    let size = rows
        .clone()
        .try_fold(16usize, |size, row| {
            size.checked_add(56)?
                .checked_add(row.key.len())?
                .checked_add(row.name.len())?
                .checked_add(row.definitions.len().checked_mul(20)?)
        })
        .expect("ordered row blob exceeds address space");
    bytes.reserve(size);
    let at = bytes.len();
    write_usize(bytes, 0);
    let start = bytes.len();
    write_usize(bytes, rows.len());
    for row in rows {
        encode_row(row, bytes);
    }
    let len = (bytes.len() - start) as u64;
    bytes[at..start].copy_from_slice(&len.to_le_bytes());
    start
}
pub fn decode_rows(bytes: &[u8], id: OrderedGroup) -> Option<Vec<Row>> {
    let mut c = Cursor::new(bytes);
    let mut rows = Vec::new();
    for _ in 0..c.count::<48>()? {
        let owner = u32::from_le_bytes(c.array()?);
        let ordinal = u32::from_le_bytes(c.array()?);
        let output = u32::from_le_bytes(c.array()?);
        let alignment = u32::from_le_bytes(c.array()?);
        let offset = u64::from_le_bytes(c.array()?);
        let len = u64::from_le_bytes(c.array()?);
        let key = c.blob()?.to_vec();
        let name = c.blob()?.to_vec();
        let count = c.count::<20>()?;
        let mut definitions = Vec::with_capacity(count);
        for _ in 0..count {
            definitions.push((u128::from_le_bytes(c.array()?), u32::from_le_bytes(c.array()?)));
        }
        let definitions = OrderedDefinitions::checked(definitions)?;
        if owner == u32::MAX
            || output >= 1 << 31
            || !alignment.is_power_of_two()
            || alignment > 8192
            || offset.checked_add(len).is_none()
            || key.is_empty()
            || group(&name) != Some(id)
        {
            return None;
        }
        rows.push(Row { owner, ordinal, output, alignment, offset, len, key, name, definitions });
    }
    c.is_done().then_some(rows)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnerUpdate {
    pub owner: Owner,
    pub rows: [Vec<Row>; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableExtent {
    output: u32,
    start: u64,
    capacity: std::num::NonZeroU64,
}
impl TableExtent {
    pub fn new(output: u32, start: u64, capacity: u64) -> Option<Self> {
        start.checked_add(capacity)?;
        Some(Self { output, start, capacity: std::num::NonZeroU64::new(capacity)? })
    }
    pub fn output(self) -> u32 {
        self.output
    }
    pub fn bounds(self) -> (u64, u64) {
        (self.start, self.start + self.capacity.get())
    }
    fn encode(self, bytes: &mut Vec<u8>) {
        bytes.extend_from_slice(&self.output.to_le_bytes());
        bytes.extend_from_slice(&self.start.to_le_bytes());
        bytes.extend_from_slice(&self.capacity.get().to_le_bytes());
    }
    fn decode(c: &mut Cursor<'_>) -> Option<Self> {
        Self::new(u32::from_le_bytes(c.array()?), u64::from_le_bytes(c.array()?), u64::from_le_bytes(c.array()?))
    }
}

/// Only owner-shape changes are durable. Current physical slots already live
/// in ordinary object details; projections are local to one transaction.
pub struct Groups<'a> {
    pub proof: Proof<'a>,
    pub updates: std::collections::BTreeMap<u32, OwnerUpdate>,
    pub extents: [Option<TableExtent>; 2],
    pub named_extents: std::collections::BTreeMap<Vec<u8>, TableExtent>,
    pub active: ActiveGroups,
    pub projected: Vec<Row>,
    pub previous: Vec<Row>,
    /// Unchanged owners whose CRT table entries a reflow moves instead of
    /// replaying them, sorted; and where each row went. Local to a patch.
    pub moved: MovableOwners,
    pub moves: Vec<Move>,
    /// The objects a patch must replay first when it cannot copy them so.
    pub fallback: Vec<u32>,
}
/// An unchanged owner's table row a reflow moved, in its output section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Move {
    pub owner: u32,
    pub output: u32,
    pub old: OldOffset,
    pub new: NewOffset,
    pub len: u64,
}
impl Move {
    pub fn changed(&self) -> bool {
        self.old.0 != self.new.0
    }
    pub fn shift(&self, base: u64, rva: u64) -> Option<u64> {
        let at = base + self.old.0;
        (at..at + self.len.max(1)).contains(&rva).then(|| rva - self.old.0 + self.new.0)
    }
}
impl<'a> Groups<'a> {
    pub fn new(proof: Proof<'a>) -> Self {
        Self {
            proof,
            updates: std::collections::BTreeMap::new(),
            extents: [None; 2],
            named_extents: Default::default(),
            active: ActiveGroups::default(),
            projected: Vec::new(),
            previous: Vec::new(),
            moved: MovableOwners::default(),
            moves: Vec::new(),
            fallback: Vec::new(),
        }
    }
    pub fn owner(&self, id: u32) -> Option<Option<Owner>> {
        if let Some(owner) = self.updates.get(&id) { Some(Some(owner.owner)) } else { self.proof.owner(id) }
    }
    pub fn note(&mut self, owner: Owner, rows: impl FnOnce() -> [Vec<Row>; 2]) -> Option<()> {
        let original = self.proof.owner(owner.id)?;
        if original == Some(owner) || original.is_none() && owner.groups.is_empty() {
            self.updates.remove(&owner.id);
        } else {
            self.updates.insert(owner.id, OwnerUpdate { owner, rows: rows() });
        }
        Some(())
    }
    pub fn encode_updates(&self, bytes: &mut Vec<u8>) {
        for extent in self.extents {
            write_usize(bytes, usize::from(extent.is_some()));
            if let Some(extent) = extent {
                extent.encode(bytes);
            }
        }
        write_usize(bytes, self.named_extents.len());
        for (name, extent) in &self.named_extents {
            write_blob(bytes, name);
            extent.encode(bytes);
        }
        write_usize(bytes, self.updates.len());
        for OwnerUpdate { owner, rows } in self.updates.values() {
            bytes.extend_from_slice(&owner.id.to_le_bytes());
            bytes.extend_from_slice(&[owner.groups.mask(), 0, 0, 0]);
            for shape in owner.shapes {
                bytes.extend_from_slice(&shape);
            }
            for block in rows {
                encode_rows(block.iter(), bytes);
            }
        }
    }
    pub fn decode_updates(proof: Proof<'a>, c: &mut Cursor<'_>, count: usize) -> Option<Self> {
        let mut this = Self::new(proof);
        for extent in &mut this.extents {
            if c.flag()? {
                *extent = Some(TableExtent::decode(c)?);
            }
        }
        for _ in 0..c.count::<21>()? {
            let name = c.blob()?.to_vec();
            let extent = TableExtent::decode(c)?;
            if name.is_empty() || this.named_extents.last_key_value().is_some_and(|(old, _)| old >= &name) {
                return None;
            }
            this.named_extents.insert(name, extent);
        }
        for _ in 0..c.count::<40>()? {
            let id = u32::from_le_bytes(c.array()?);
            let mask = c.array::<4>()?;
            let groups = ActiveGroups::from_mask(mask[0])?;
            let shapes = [c.array()?, c.array()?];
            if id as usize >= count
                || mask[1..] != [0; 3]
                || this.updates.last_key_value().is_some_and(|(&previous, _)| previous >= id)
            {
                return None;
            }
            let rows = [decode_rows(c.blob()?, TLS)?, decode_rows(c.blob()?, CALLBACKS)?];
            if rows.iter().flatten().any(|row| row.owner != id) {
                return None;
            }
            let owner = Owner { id, groups, shapes };
            this.updates.insert(id, OwnerUpdate { owner, rows });
        }
        Some(this)
    }
}

impl<'a> Groups<'a> {
    pub fn encode_option(value: Option<&Self>, bytes: &mut Vec<u8>) {
        write_usize(bytes, usize::from(value.is_some()));
        if let Some(value) = value {
            value.encode_updates(bytes);
        }
    }
    pub fn decode_option(seed: &'a [u8], c: &mut Cursor<'_>, count: usize) -> Option<Option<Box<Self>>> {
        if !c.flag()? {
            return seed.is_empty().then_some(None);
        }
        Some(Some(Box::new(Self::decode_updates(Proof::borrowed(seed)?, c, count)?)))
    }
    pub fn participants(&self, mask: ActiveGroups, count: usize) -> Option<Vec<u32>> {
        let mut owners = Vec::new();
        let mut updates = self.updates.iter();
        let mut next = updates.next();
        let mut previous = None;
        if !self.proof.bytes().is_empty() {
            let mut c = Cursor::new(self.proof.bytes().strip_prefix(MAGIC)?);
            let directory = c.blob()?.as_chunks::<72>().0;
            owners.reserve(directory.len() + self.updates.len());
            for row in directory {
                let (id, groups) = directory_header(row)?;
                if id as usize >= count || previous.is_some_and(|old| old >= id) {
                    return None;
                }
                previous = Some(id);
                // Keep only the key and mask hot. Neither the shape hashes
                // nor the rows participate in this merge.
                let mut selected = (id, groups.0);
                while let Some((&key, update)) = next {
                    if key > id {
                        break;
                    }
                    next = updates.next();
                    let changed = &update.owner;
                    if key == id {
                        selected = (changed.id, changed.groups);
                        break;
                    }
                    if changed.groups.intersects(mask) {
                        owners.push(changed.id);
                    }
                }
                if selected.1.intersects(mask) {
                    owners.push(selected.0);
                }
            }
        }
        if self.proof.bytes().is_empty() {
            owners.reserve(self.updates.len());
        }
        for (_, update) in next.into_iter().chain(updates) {
            if update.owner.groups.intersects(mask) {
                owners.push(update.owner.id);
            }
        }
        Some(owners)
    }
}

pub fn valid_alignments(alignments: &[(u32, u16)], objects: usize) -> bool {
    alignments.iter().all(|&(oi, _)| (oi as usize) < objects) && alignments.windows(2).all(|rows| rows[0].0 < rows[1].0)
}

/// The shared stable PE incremental symbol identity.
pub fn symbol_key(name: &[u8]) -> u128 {
    const SEED: u64 = 0x5045_494e;
    // Names of up to 240 bytes need no secret; longer ones fail without one,
    // and take the call that copies the default secret for any name.
    twox_hash::XxHash3_128::oneshot_with_seed_and_secret(SEED, &[], name)
        .unwrap_or_else(|_| twox_hash::XxHash3_128::oneshot_with_seed(SEED, name))
}

/// A definition no name has: `owner` itself refers to the row by a symbol of
/// its own, which no list of a name's users says.
pub fn private_use_key(owner: u32) -> u128 {
    u128::MAX - u128::from(owner)
}

impl Proof<'_> {
    /// Read only one owner's indexed contribution block on its first edit.
    pub fn owner_rows(&self, owner: u32, group: OrderedGroup) -> Option<Vec<Row>> {
        if self.bytes().is_empty() {
            return Some(Vec::new());
        }
        let mut c = Cursor::new(self.bytes().strip_prefix(MAGIC)?);
        let directory = c.blob()?.as_chunks::<72>().0;
        let at = directory.partition_point(|r| Le::get_at::<u32>(r, 0) < owner);
        let Some(row) = directory.get(at).filter(|r| Le::get_at::<u32>(&r[..], 0) == owner) else {
            return Some(Vec::new());
        };
        self.owner(owner)??;
        let at = 40 + group.index() * 16;
        let start = usize::try_from(u64::from_le_bytes(row[at..at + 8].try_into().ok()?)).ok()?;
        let len = usize::try_from(u64::from_le_bytes(row[at + 8..at + 16].try_into().ok()?)).ok()?;
        if len == 0 {
            return (start == 0).then(Vec::new);
        }
        for id in OrderedGroup::ALL {
            c.array::<16>()?;
            let data = c.blob()?;
            if id != group {
                continue;
            }
            let mut c = Cursor::new(data.get(start..start.checked_add(len)?)?);
            let expected = c.array::<16>()?;
            let data = c.blob()?;
            if !c.is_done() || hash(data) != expected {
                return None;
            }
            let rows = decode_rows(data, id)?;
            return rows.iter().all(|r| r.owner == owner).then_some(rows);
        }
        None
    }
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OldOffset(pub u64);
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NewOffset(pub u64);

/// Unchanged owners a callbacks reflow may keep out of the patch, their
/// rows copied (`bald_pe_incr_ordered::moved`). A TLS reflow replays them.
#[derive(Default, Clone)]
pub struct MovableOwners(Vec<u32>);
impl MovableOwners {
    pub fn prove(active: ActiveGroups, mut missing: Vec<u32>) -> Result<Self, Vec<u32>> {
        missing.sort_unstable();
        if !missing.is_empty() && !active.callbacks_only() {
            return Err(missing);
        }
        Ok(Self(missing))
    }
    pub fn ids(&self) -> &[u32] {
        &self.0
    }
    pub fn contains(&self, owner: u32) -> bool {
        self.0.binary_search(&owner).is_ok()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

#[test]
fn move_requires_a_callbacks_reflow_only() {
    let mut active = ActiveGroups::default();
    active.insert(CALLBACKS);
    assert_eq!(MovableOwners::prove(active, vec![3, 1]).unwrap().ids(), &[1, 3]);
    active.insert(TLS);
    assert_eq!(MovableOwners::prove(active, vec![3, 1]).err(), Some(vec![1, 3]));
    assert!(MovableOwners::prove(active, Vec::new()).unwrap().is_empty());
}

#[test]
fn only_strict_nonreserved_owner_directories_can_be_written() {
    let owner = |id| Owner { id, groups: ActiveGroups::from_mask(3).unwrap(), shapes: [[0; 16]; 2] }.base().unwrap();
    assert!(OrderedOwners::checked(&[]).is_some());
    assert!(OrderedOwners::checked(&[owner(0), owner(u32::MAX - 1)]).is_some());
    assert!(OrderedOwners::checked(&[owner(2), owner(2)]).is_none());
    assert!(OrderedOwners::checked(&[owner(2), owner(1)]).is_none());
    assert!(OrderedOwners::checked(&[owner(u32::MAX)]).is_none());
}
