#![forbid(unsafe_code)]
//! The definitions that section GC (`/OPT:REF`, `--gc-sections`) kept out
//! of a PE image. The image's name table does not have them, so a patch
//! would take a new reference to one for an undefined name. This table says
//! which object defines it, to be laid out again with the section it needs.
use bald_cache_codec::Cursor;
use std::borrow::Cow;
use std::collections::BTreeMap;

/// Where a definition that a full link collected is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Row {
    /// The object whose copy a full link selected.
    pub owner: u32,
    /// Whether other objects may define it too (an ANY COMDAT).
    pub shared: bool,
    /// Whether it is only a weak external's default.
    pub weak: bool,
    /// Whether a patch has since put it into the image. Its row stays for
    /// its users, which the image's own records do not know.
    pub live: bool,
}

const ROW: usize = 20;
const USER: usize = 8;
const SHARED: u32 = 1 << 31;
const WEAK: u32 = 1 << 30;
const LIVE: u32 = 1 << 29;

impl Row {
    fn encode(self) -> u32 {
        let bit = |set, bit| if set { bit } else { 0 };
        self.owner | bit(self.shared, SHARED) | bit(self.weak, WEAK) | bit(self.live, LIVE)
    }
    fn decode(word: u32) -> Self {
        Self { owner: word & (LIVE - 1), shared: word & SHARED != 0, weak: word & WEAK != 0, live: word & LIVE != 0 }
    }
}

/// The full link's rows and who refers to them, which patches leave as they
/// are, and what patches have changed since (`None`: defined no more).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Collected<'a> {
    /// The number of rows, the rows by key, and (row, object) for each object
    /// that refers to a row's name undefined: from code left out as well.
    base: Cow<'a, [u8]>,
    edits: BTreeMap<u128, Option<Row>>,
    /// Sorted: (name, object) for the names that only code left out of an
    /// object refers to, of objects patches laid out.
    users: Vec<(u128, u32)>,
    /// Sorted: the objects with an entry of a table that the program walks,
    /// such as a `.CRT$XCU` initializer, that goes when its COMDAT goes.
    entries: Vec<u32>,
}

fn word(bytes: &[u8]) -> u32 {
    bytes.first_chunk::<4>().map_or(0, |word| u32::from_le_bytes(*word))
}

fn row(bytes: &[u8; ROW]) -> (u128, u32) {
    let (key, rest) = bytes.split_first_chunk::<16>().unwrap_or((&[0; 16], &[]));
    (u128::from_le_bytes(*key), word(rest))
}

fn user(bytes: &[u8; USER]) -> (u32, u32) {
    (word(bytes), word(&bytes[4..]))
}

type Tables<'b> = (&'b [[u8; ROW]], &'b [[u8; USER]]);

/// The rows and users of a base, if it has the form of one.
fn tables(base: &[u8]) -> Option<Tables<'_>> {
    let (count, rest) = base.split_at_checked(4)?;
    let (rows, users) = rest.split_at_checked((word(count) as usize).checked_mul(ROW)?)?;
    let (users, rest) = users.as_chunks::<USER>();
    rest.is_empty().then_some((rows.as_chunks::<ROW>().0, users))
}

impl<'a> Collected<'a> {
    /// `references`: the names each object refers to undefined, of which
    /// those without a row are passed over. `None` if an object's index does
    /// not fit a row. Of several rows for a name the full link's choice
    /// stands: the first object's, a weak default only where there is no other.
    pub fn record(mut rows: Vec<(u128, Row)>, references: &[(u128, u32)]) -> Option<Collected<'static>> {
        if rows.iter().any(|(_, row)| row.owner >= LIVE) {
            return None;
        }
        rows.sort_by_key(|&(key, row)| (key, row.weak, row.owner));
        rows.dedup_by_key(|row| row.0);
        let mut users: Vec<(u32, u32)> = (references.iter())
            .filter_map(|(key, object)| {
                let at = rows.binary_search_by_key(key, |row| row.0).ok()?;
                Some((u32::try_from(at).ok()?, *object))
            })
            .collect();
        users.sort_unstable();
        users.dedup();
        let mut base = Vec::with_capacity(4 + rows.len() * ROW + users.len() * USER);
        base.extend_from_slice(&u32::try_from(rows.len()).ok()?.to_le_bytes());
        for (key, row) in rows {
            base.extend_from_slice(&key.to_le_bytes());
            base.extend_from_slice(&row.encode().to_le_bytes());
        }
        for (row, object) in users {
            base.extend_from_slice(&row.to_le_bytes());
            base.extend_from_slice(&object.to_le_bytes());
        }
        Some(Collected { base: base.into(), ..Default::default() })
    }

    fn rows(&self) -> &[[u8; ROW]] {
        tables(&self.base).map_or(&[], |tables| tables.0)
    }

    /// The row of a name, whether the image has its definition by now or not.
    pub fn row(&self, key: u128) -> Option<Row> {
        if let Some(edit) = self.edits.get(&key) {
            return *edit;
        }
        let rows = self.rows();
        let at = rows.binary_search_by_key(&key, |bytes| row(bytes).0).ok()?;
        Some(Row::decode(row(&rows[at]).1))
    }

    /// The row of a name whose definition the image does not have.
    pub fn get(&self, key: u128) -> Option<Row> {
        self.row(key).filter(|row| !row.live)
    }

    pub fn set(&mut self, key: u128, row: Option<Row>) {
        if self.row(key) != row {
            self.edits.insert(key, row);
        }
    }

    /// The names whose definitions `owns` takes.
    pub fn owned(&self, owns: impl Fn(u32) -> bool) -> Vec<(u128, Row)> {
        let recorded = (self.rows().iter().map(row)).map(|(key, word)| (key, Row::decode(word)));
        (recorded.filter(|(key, row)| owns(row.owner) && !self.edits.contains_key(key)))
            .chain(self.edits.iter().filter_map(|(&key, row)| Some((key, (*row)?))).filter(|(_, row)| owns(row.owner)))
            .collect()
    }

    /// Whether an object refers to the name that is neither `patched` now nor,
    /// going by the full link's record, by an earlier patch (`superseded`).
    pub fn used(&self, key: u128, patched: impl Fn(u32) -> bool, superseded: impl Fn(u32) -> bool) -> bool {
        let recorded = || {
            let (rows, users) = tables(&self.base)?;
            let at = rows.binary_search_by_key(&key, |bytes| row(bytes).0).ok()?;
            let start = users.partition_point(|bytes| (user(bytes).0 as usize) < at);
            let mut users = users[start..].iter().map(user).take_while(|user| user.0 as usize == at);
            Some(users.any(|(_, object)| !patched(object) && !superseded(object)))
        };
        let start = self.users.partition_point(|user| user.0 < key);
        self.users[start..].iter().take_while(|user| user.0 == key).any(|user| !patched(user.1))
            || recorded() == Some(true)
    }

    /// The names that `selects` objects referred to when they were last laid
    /// out: the full link's record says so of all but `superseded` ones.
    pub fn referred(&self, selects: impl Fn(u32) -> bool, superseded: impl Fn(u32) -> bool) -> Vec<u128> {
        let mut keys: Vec<u128> = self.uses(selects, superseded).into_iter().map(|(key, _)| key).collect();
        keys.sort_unstable();
        keys.dedup();
        keys
    }

    /// `referred`, with the object of each.
    pub fn uses(&self, selects: impl Fn(u32) -> bool, superseded: impl Fn(u32) -> bool) -> Vec<(u128, u32)> {
        let (rows, users) = tables(&self.base).unwrap_or_default();
        let recorded = (users.iter().map(user)).filter(|&(_, object)| selects(object) && !superseded(object));
        (recorded.filter_map(|(at, object)| Some((row(rows.get(at as usize)?).0, object))))
            .chain(self.users.iter().copied().filter(|user| selects(user.1)))
            .collect()
    }

    /// The objects for which `used` is true.
    pub fn users(&self, key: u128, patched: impl Fn(u32) -> bool, superseded: impl Fn(u32) -> bool) -> Vec<u32> {
        let (rows, users) = tables(&self.base).unwrap_or_default();
        let start = self.users.partition_point(|user| user.0 < key);
        let since = self.users[start..].iter().take_while(|user| user.0 == key).map(|user| user.1);
        let mut found: Vec<u32> = since.filter(|&object| !patched(object)).collect();
        if let Ok(at) = rows.binary_search_by_key(&key, |bytes| row(bytes).0) {
            let start = users.partition_point(|bytes| (user(bytes).0 as usize) < at);
            let recorded = users[start..].iter().map(user).take_while(|user| user.0 as usize == at).map(|user| user.1);
            found.extend(recorded.filter(|&object| !patched(object) && !superseded(object)));
        }
        found
    }

    /// Note the names that only the code left out of `patched` objects uses.
    pub fn refer(&mut self, patched: impl Fn(u32) -> bool, users: impl IntoIterator<Item = (u128, u32)>) {
        self.users.retain(|user| !patched(user.1));
        self.users.extend(users);
        self.users.sort_unstable();
        self.users.dedup();
    }

    /// Note which of the `patched` objects have table `entries` to lose. A
    /// full link's record takes all of them.
    pub fn enter(&mut self, patched: impl Fn(u32) -> bool, entries: impl IntoIterator<Item = u32>) {
        self.entries.retain(|&object| !patched(object));
        self.entries.extend(entries);
        self.entries.sort_unstable();
        self.entries.dedup();
    }

    /// The objects with table entries that section GC could leave out.
    pub fn entries(&self) -> &[u32] {
        &self.entries
    }

    /// The part patches do not change, as `parse` reads it.
    pub fn base(&self) -> &[u8] {
        &self.base
    }

    pub fn write_edits(this: Option<&Self>, out: &mut Vec<u8>) {
        use bald_cache_codec::write_usize;
        let Some(this) = this else { return write_usize(out, 0) };
        write_usize(out, this.edits.len() + 1);
        for (key, row) in &this.edits {
            out.extend_from_slice(&key.to_le_bytes());
            out.extend_from_slice(&row.map_or(u32::MAX, Row::encode).to_le_bytes());
        }
        write_usize(out, this.users.len());
        for (key, object) in &this.users {
            out.extend_from_slice(&key.to_le_bytes());
            out.extend_from_slice(&object.to_le_bytes());
        }
        write_usize(out, this.entries.len());
        for object in &this.entries {
            out.extend_from_slice(&object.to_le_bytes());
        }
    }

    /// The table of `base` and of the edits at `c`: `Some(None)` for an image
    /// linked without section GC. `objects`: how many the state has.
    pub fn parse(base: &'a [u8], c: &mut Cursor<'_>, objects: usize) -> Option<Option<Self>> {
        let Some(edits) = c.num()?.checked_sub(1) else { return base.is_empty().then_some(None) };
        let valid = |word: u32| (Row::decode(word).owner as usize) < objects;
        if !base.is_empty() {
            let (rows, users) = tables(base)?;
            let linked = |bytes| (user(bytes).0 as usize) < rows.len();
            if !rows.is_sorted_by(|a, b| row(a).0 < row(b).0)
                || !rows.iter().all(|bytes| valid(row(bytes).1))
                || !users.is_sorted_by(|a, b| user(a) < user(b))
                || !users.iter().all(linked)
            {
                return None;
            }
        }
        let mut table = Self { base: base.into(), ..Default::default() };
        for _ in 0..edits {
            let key = u128::from_le_bytes(c.array()?);
            let word = u32::from_le_bytes(c.array()?);
            let edit = (word != u32::MAX).then(|| Row::decode(word));
            if edit.is_some() && !valid(word) || table.edits.insert(key, edit).is_some() {
                return None;
            }
        }
        for _ in 0..c.num()? {
            table.users.push((u128::from_le_bytes(c.array()?), u32::from_le_bytes(c.array()?)));
        }
        for _ in 0..c.num()? {
            table.entries.push(u32::from_le_bytes(c.array()?));
        }
        let entries = table.entries.is_sorted_by(|a, b| a < b) && table.entries.iter().all(|&o| (o as usize) < objects);
        (entries && table.users.is_sorted_by(|a, b| a < b)).then_some(Some(table))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(owner: u32) -> Row {
        Row { owner, ..Row::default() }
    }

    #[test]
    fn edits_replace_rows_and_survive_a_round_trip() {
        let shared = |owner| Row { shared: true, ..at(owner) };
        let weak = Row { weak: true, ..at(0) };
        let rows = vec![(7, shared(2)), (3, at(1)), (7, shared(0)), (9, at(1)), (9, weak), (11, weak)];
        let mut table = Collected::record(rows, &[(9, 2), (7, 1), (8, 1), (9, 0), (9, 2)]).unwrap();
        // A full link selects the first object's copy, and a weak default last.
        assert_eq!((table.get(7), table.get(9), table.get(11)), (Some(shared(0)), Some(at(1)), Some(weak)));
        table.set(3, None);
        table.set(5, Some(at(2)));
        table.set(9, Some(at(1)));
        table.set(7, Some(Row { live: true, ..shared(0) }));
        assert_eq!((table.get(3), table.get(4), table.get(7)), (None, None, None));
        assert_eq!(table.owned(|owner| owner != 0), [(9, at(1)), (5, at(2))]);
        table.refer(|_| false, [(5, 1), (3, 0), (5, 1)]);
        table.enter(|_| true, [2, 0]);
        table.enter(|object| object == 0, [1]);
        assert_eq!(table.entries(), [1, 2]);
        let mut edits = Vec::new();
        Collected::write_edits(Some(&table), &mut edits);
        let read = |objects| Collected::parse(table.base(), &mut Cursor::new(&edits), objects);
        assert_eq!(read(3), Some(Some(table.clone())));
        assert_eq!(read(2), None, "a row of an object the state lacks");
        for end in 0..table.base().len() {
            let _ = Collected::parse(&table.base()[..end], &mut Cursor::new(&edits), 3);
        }
    }

    #[test]
    fn users_count_until_a_patch_lays_them_out_again() {
        let mut table = Collected::record(vec![(9, at(1))], &[(9, 2), (9, 3)]).unwrap();
        assert!(table.used(9, |_| false, |_| false));
        assert!(table.used(9, |object| object == 2, |_| false));
        assert!(!table.used(9, |object| object == 2, |object| object == 3));
        assert!(!table.used(8, |_| false, |_| false));
        assert_eq!(table.referred(|object| object == 2, |_| false), [9]);
        assert!(table.referred(|_| true, |_| true).is_empty());
        table.refer(|object| object == 2, [(9, 2), (8, 2)]);
        assert!(table.used(9, |_| false, |_| true) && table.used(8, |_| false, |_| true));
        assert_eq!(table.referred(|object| object == 2, |_| true), [8, 9]);
        table.refer(|object| object == 2, []);
        assert!(!table.used(9, |_| false, |_| true));
        // The users of a name that comes back are still known.
        table.set(9, Some(Row { live: true, ..at(1) }));
        assert!(table.get(9).is_none() && table.used(9, |_| false, |_| false));
    }

    #[test]
    fn a_link_without_gc_has_no_table() {
        let mut edits = Vec::new();
        Collected::write_edits(None, &mut edits);
        assert_eq!(Collected::parse(&[], &mut Cursor::new(&edits), 1), Some(None));
        assert_eq!(Collected::parse(&[0; 4], &mut Cursor::new(&edits), 1), None);
        assert_eq!(Collected::record(Vec::new(), &[(1, 0)]).unwrap().get(1), None);
        assert!(Collected::record(vec![(1, at(LIVE))], &[]).is_none());
    }
}
