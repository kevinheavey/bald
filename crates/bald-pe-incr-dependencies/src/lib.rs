//! Exact users of high-degree bindings, decoded one requested name at a time.
//! Most names retain the existing inline/few-user representation. Empty overflow
//! data has no header or allocation; root-only rows retain their explicit obligation.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::{read_u32_le, read_u64_le};

const MAGIC: &[u8; 8] = b"BPEREFDP";
const ROW: usize = 20;

pub struct Users {
    pub rooted: bool,
    pub objects: Vec<u32>,
}

/// Each tuple is a name-table index, whether an external root keeps its
/// address, and sorted object users. Delta coding keeps dense owner groups small.
pub fn encode(mut groups: Vec<(u32, bool, Vec<u32>)>) -> Vec<u8> {
    for (_, _, objects) in &mut groups {
        objects.retain(|&object| object != u32::MAX);
        objects.sort_unstable();
        objects.dedup();
    }
    groups.retain(|entry| entry.1 || !entry.2.is_empty());
    if groups.is_empty() {
        return Vec::new();
    }
    groups.sort_unstable_by_key(|entry| entry.0);
    assert!(groups.windows(2).all(|pair| pair[0].0 < pair[1].0));
    let mut out = MAGIC.to_vec();
    out.extend_from_slice(&(groups.len() as u32).to_le_bytes());
    out.resize(12 + groups.len() * ROW, 0);
    for (i, (name, rooted, objects)) in groups.into_iter().enumerate() {
        let start = out.len();
        out.push(u8::from(rooted));
        put(&mut out, objects.len() as u32);
        let mut previous = 0;
        for object in objects {
            put(&mut out, object - previous);
            previous = object;
        }
        let at = 12 + i * ROW;
        Le::put_at::<u32>(&mut out, at, name);
        Le::put_at(&mut out, at + 4, start as u64);
        let len = (out.len() - start) as u64;
        out[at + 12..at + ROW].copy_from_slice(&len.to_le_bytes());
    }
    out
}

/// Lookup touches the small directory and only this name's owner group.
/// Missing or malformed data never proves that a binding may move.
pub fn users(bytes: &[u8], name: u32, object_count: usize) -> Option<Users> {
    let mut objects = Vec::new();
    let rooted = each_user(bytes, name, object_count, |object| {
        objects.push(object);
        true
    })?;
    let UserTraversal::Complete { rooted } = rooted else { return None };
    Some(Users { rooted, objects })
}

#[derive(Debug, PartialEq, Eq)]
pub enum UserTraversal {
    Complete { rooted: bool },
    Stopped,
}

impl UserTraversal {
    pub fn accepts(self, root_covered: impl FnOnce() -> bool) -> bool {
        match self {
            Self::Stopped => false,
            Self::Complete { rooted } => !rooted || root_covered(),
        }
    }
}

/// The names that have groups.
pub fn names(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    let count = if bytes.starts_with(MAGIC) { read_u32_le(bytes, 8).unwrap_or(0) as usize } else { 0 };
    let rows = bytes.get(12..).unwrap_or_default().as_chunks::<ROW>().0;
    rows.iter().take(count).filter_map(|row| read_u32_le(row, 0))
}

/// Stop at the first rejected user without decoding the rest. Only a
/// complete walk certifies root status. Missing or invalid data returns None.
pub fn each_user(
    bytes: &[u8],
    name: u32,
    object_count: usize,
    mut each: impl FnMut(u32) -> bool,
) -> Option<UserTraversal> {
    if bytes.get(..8)? != MAGIC {
        return None;
    }
    let count = read_u32_le(bytes, 8)? as usize;
    let end = count.checked_mul(ROW)?.checked_add(12)?;
    bytes.get(..end)?;
    let (mut low, mut high) = (0, count);
    while low < high {
        let mid = low + (high - low) / 2;
        if read_u32_le(bytes, 12 + mid * ROW)? < name {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    if low == count {
        return None;
    }
    let at = 12 + low * ROW;
    if read_u32_le(bytes, at)? != name {
        return None;
    }
    let start = usize::try_from(read_u64_le(bytes, at + 4)?).ok()?;
    let len = usize::try_from(read_u64_le(bytes, at + 12)?).ok()?;
    if start < end {
        return None;
    }
    let mut rest = bytes.get(start..start.checked_add(len)?)?;
    let rooted = match *rest.first()? {
        0 => false,
        1 => true,
        _ => return None,
    };
    rest = &rest[1..];
    let count = num(&mut rest)? as usize;
    if count == 0 && !rooted || count > rest.len() {
        return None;
    }
    let mut previous = 0u32;
    for index in 0..count {
        let delta = num(&mut rest)?;
        if index != 0 && delta == 0 {
            return None;
        }
        let object = previous.checked_add(delta)?;
        if object as usize >= object_count {
            return None;
        }
        if !each(object) {
            return Some(UserTraversal::Stopped);
        }
        previous = object;
    }
    rest.is_empty().then_some(UserTraversal::Complete { rooted })
}

fn put(out: &mut Vec<u8>, mut value: u32) {
    while value >= 128 {
        out.push((value as u8) | 128);
        value >>= 7;
    }
    out.push(value as u8);
}
fn num(rest: &mut &[u8]) -> Option<u32> {
    let mut value = 0;
    for shift in (0..35).step_by(7) {
        let byte = *rest.first()?;
        *rest = &rest[1..];
        if shift == 28 && byte > 15 {
            return None;
        }
        value |= u32::from(byte & 127) << shift;
        if byte & 128 == 0 {
            return (shift == 0 || byte != 0).then_some(value);
        }
    }
    None
}

#[test]
fn traversal_distinguishes_a_rejected_user_from_bad_bytes() {
    let bytes = encode(vec![(2, true, vec![1, 3])]);
    assert_eq!(names(&bytes).collect::<Vec<_>>(), [2]);
    assert_eq!(names(&[]).count(), 0);
    assert_eq!(each_user(&bytes, 2, 4, |_| false), Some(UserTraversal::Stopped));
    assert_eq!(each_user(&bytes, 2, 4, |_| true), Some(UserTraversal::Complete { rooted: true }));
    assert_eq!(each_user(&bytes, 2, 3, |_| true), None);
}
