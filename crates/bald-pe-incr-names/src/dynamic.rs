//! Mutable bindings store provider provenance in their existing 32-byte wire row.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_codec::{Cursor, write_usize};
use bald_pe_incr_model::Resolved;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Binding {
    pub key: u128,
    tag: u64,
    value: u64,
}
const _: () = assert!(std::mem::size_of::<Binding>() == 32);
const _: () = assert!(std::mem::size_of::<Binding>() <= std::mem::size_of::<(u128, Resolved)>());
impl Binding {
    #[inline]
    pub fn new<const WEAK: bool>(key: u128, resolved: Resolved) -> Self {
        let (kind, value, section) = match resolved {
            Resolved::Defined { rva, out } => (0u64, rva, u64::from(out)),
            Resolved::Absolute(value) => (1, value, 0),
            Resolved::Address(value) => (2, value, 0),
            Resolved::Gone => (3, 0, 0),
        };
        Self { key, value, tag: kind | (u64::from(WEAK && kind != 3) << 4) | (section << 8) }
    }
    pub fn direct((key, value): (u128, Resolved)) -> Self {
        Self::new::<false>(key, value)
    }
    #[inline]
    pub fn is_weak(&self) -> bool {
        self.tag & 16 != 0
    }
    /// This definition, marked as a COMDAT leader a patch kept, selected
    /// as ANY: a later patch's copy of it is alike to keep or discard.
    pub fn with_any_comdat(self) -> Self {
        if self.tag & 15 == 0 { Self { tag: self.tag | 32, ..self } } else { self }
    }
    #[inline]
    pub fn is_any_comdat(&self) -> bool {
        self.tag & 32 != 0
    }
    #[inline]
    pub fn resolved(&self) -> Resolved {
        match self.tag & 15 {
            0 => Resolved::Defined { rva: self.value, out: (self.tag >> 8) as u32 },
            1 => Resolved::Absolute(self.value),
            2 => Resolved::Address(self.value),
            _ => Resolved::Gone,
        }
    }
}
pub fn put_names(out: &mut Vec<u8>, names: &[Binding]) {
    write_usize(out, names.len());
    for name in names {
        out.extend_from_slice(&name.key.to_le_bytes());
        out.extend_from_slice(&name.tag.to_le_bytes());
        out.extend_from_slice(&name.value.to_le_bytes());
    }
}
#[inline(always)]
pub fn read_names(c: &mut Cursor<'_>) -> Option<Vec<Binding>> {
    let count = c.count::<32>()?;
    if count == 0 {
        return Some(Vec::new());
    }
    read_present(c, count)
}
#[inline]
fn read_binding(row: &[u8; 32]) -> Option<Binding> {
    let key = u128::from_le_bytes(row[..16].try_into().unwrap());
    let tag = Le::get_at::<u64>(row, 16);
    let value = u64::from_le_bytes(row[24..].try_into().unwrap());
    let kind = tag & 15;
    if kind > 3
        || tag & 0xc0 != 0
        || (kind != 0 && tag & 32 != 0)
        || (kind != 0 && tag >> 8 != 0)
        || (kind == 0 && tag >> 8 > u64::from(u32::MAX))
        || (kind == 3 && tag & 16 != 0)
    {
        return None;
    }
    Some(Binding { key, tag, value })
}
#[inline(never)]
fn read_present(c: &mut Cursor<'_>, count: usize) -> Option<Vec<Binding>> {
    if count <= 2 {
        let first = read_binding(c.take(32)?.try_into().ok()?)?;
        if count == 1 {
            return Some(Vec::from([first]));
        }
        let second = read_binding(c.take(32)?.try_into().ok()?)?;
        return (first.key < second.key).then(|| Vec::from([first, second]));
    }
    let mut names = Vec::with_capacity(count);
    // count() proves that every complete 32-byte row is available.
    let bytes = &c.remaining()[..count * 32];
    for (index, row) in bytes.as_chunks::<32>().0.iter().enumerate() {
        let Some(name) = read_binding(row) else {
            c.take((index + 1) * 32)?;
            return None;
        };
        if names.last().is_some_and(|row: &Binding| row.key >= name.key) {
            c.take((index + 1) * 32)?;
            return None;
        }
        names.push(name);
    }
    c.take(count * 32)?;
    Some(names)
}

/// The names patches since the full link defined or retired, by key: the
/// sorted list a state decodes, and beside it in a tree what the patch
/// under way adds. A large patch adds thousands, each in logarithmic time,
/// not by moving the whole list; the two merge once, when encoded.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Added {
    base: Vec<Binding>,
    recent: std::collections::BTreeMap<u128, Binding>,
}

impl Added {
    /// `base` sorted by key, each key once.
    pub fn from_sorted(base: Vec<Binding>) -> Self {
        Self { base, recent: Default::default() }
    }

    pub fn get(&self, key: u128) -> Option<&Binding> {
        self.recent
            .get(&key)
            .or_else(|| self.base.binary_search_by_key(&key, |row| row.key).ok().map(|at| &self.base[at]))
    }

    pub fn contains(&self, key: u128) -> bool {
        self.get(key).is_some()
    }

    /// Record `binding`, replacing any of its key.
    pub fn insert(&mut self, binding: Binding) {
        self.recent.insert(binding.key, binding);
    }

    /// An unreferenced definition is recorded anew even if it stays put.
    /// Accept an exact repeat of the last patch's binding, or, on the
    /// first edit, the same direct definition from a proved object.
    pub fn unchanged(&self, cold: &super::Names<'_>, proved: impl Fn(u32) -> bool) -> bool {
        self.recent.values().all(|row| {
            if let Ok(at) = self.base.binary_search_by_key(&row.key, |old| old.key) {
                return self.base[at] == *row;
            }
            cold.search(row.key)
                .is_ok_and(|at| cold.owner(at).is_some_and(&proved) && Binding::direct(cold.at(at)) == *row)
        })
    }

    /// All, sorted by key.
    pub fn to_vec(&self) -> Vec<Binding> {
        let mut out = Vec::with_capacity(self.base.len() + self.recent.len());
        let mut recent = self.recent.values().peekable();
        for row in &self.base {
            while recent.peek().is_some_and(|next| next.key < row.key) {
                out.extend(recent.next());
            }
            if recent.peek().is_some_and(|next| next.key == row.key) {
                out.extend(recent.next());
            } else {
                out.push(*row);
            }
        }
        out.extend(recent);
        out
    }
}
