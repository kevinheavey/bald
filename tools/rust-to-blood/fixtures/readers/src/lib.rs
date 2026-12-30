//! Readers that functions and closures move along, and what is read outlasting them.

pub struct Reader<'a> {
    pub bytes: &'a [u8],
    pub at: usize,
}

impl<'a> Reader<'a> {
    pub fn byte(&mut self) -> Option<u8> {
        let byte = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(byte)
    }
    pub fn block(&mut self) -> Option<(u8, &'a [u8])> {
        let kind = self.byte()?;
        let len = self.byte()? as usize;
        let block = self.bytes.get(self.at..self.at + len)?;
        self.at += len;
        Some((kind, block))
    }
    /// Counted records. A closure moves the reader.
    pub fn list<T>(&mut self, mut read: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let count = self.byte()?;
        let mut records = Vec::new();
        for _ in 0..count {
            records.push(read(self)?);
        }
        Some(records)
    }
}

pub fn pairs(bytes: &[u8]) -> Option<(Vec<(u8, u8)>, usize)> {
    let mut r = Reader { bytes, at: 0 };
    let mut sum = 0;
    let pairs = r.list(|r| {
        let (a, b) = (r.byte()?, r.byte()?);
        sum += usize::from(a);
        if a > b {
            return None;
        }
        Some((a, b))
    })?;
    let rest = r.list(|r| r.byte())?;
    Some((pairs, sum * 1000 + rest.len() * 100 + r.at))
}
fn small(r: &mut Reader<'_>) -> Option<u8> {
    r.byte().filter(|b| *b < 9)
}
pub fn by_name(bytes: &[u8]) -> Option<Vec<u8>> {
    Reader { bytes, at: 0 }.list(small)
}
pub fn nested(bytes: &[u8]) -> Option<Vec<Vec<u8>>> {
    let mut r = Reader { bytes, at: 0 };
    r.list(|r| r.list(|r| r.byte()))
}

pub struct Tables<'a> {
    pub first: &'a [u8],
    pub last: &'a [u8],
    pub count: usize,
}
/// The reader ends here, and what it read does not.
pub fn tables(bytes: &[u8]) -> Option<Tables<'_>> {
    let mut r = Reader { bytes, at: 0 };
    let mut tables = Tables { first: &[], last: &[], count: 0 };
    while r.at < bytes.len() {
        let (kind, block) = r.block()?;
        match kind {
            0 => return None,
            1 if tables.first.is_empty() => tables.first = inner(block)?,
            _ => tables.last = block,
        }
        tables.count += 1;
    }
    Some(tables)
}
fn inner(block: &[u8]) -> Option<&[u8]> {
    let mut r = Reader { bytes: block, at: 0 };
    let (_, inside) = r.block()?;
    Some(inside)
}

fn put(row: &mut [u8; 4], at: usize, v: u16) {
    row[at..at + 2].copy_from_slice(&v.to_le_bytes());
}
fn fold<const N: usize>(row: &mut [u8; N]) -> u8 {
    if row[0] == 9 {
        return 9;
    }
    row[N - 1] = row[N - 1].wrapping_add(row[0]);
    row[N - 1]
}
/// Each row is an array in the list.
pub fn rows(values: &[u16]) -> (Vec<u8>, u32) {
    let mut out = vec![7];
    let start = out.len();
    out.resize(start + 4 * values.len(), 1);
    let mut sum = 0;
    for (row, &v) in out[start..].as_chunks_mut::<4>().0.iter_mut().zip(values) {
        put(row, 1, v);
        put(row, 0, v + 1);
        sum += u32::from(fold(row));
    }
    let mut own = [9, 0, 0];
    sum += u32::from(fold(&mut own));
    own[0] = 200;
    sum += u32::from(fold(&mut own)) + u32::from(own[2]);
    (out, sum)
}

/// How much room there is can't be seen.
pub fn trimmed(mut bytes: Vec<u8>) -> Vec<u8> {
    if bytes.capacity() > bytes.len().saturating_mul(2).saturating_add(16) {
        bytes.shrink_to_fit();
    }
    bytes
}
// The number is seen here.
pub fn room(bytes: &Vec<u8>) -> bool {
    bytes.capacity() > 100
}
pub fn shrunk(bytes: &mut Vec<u8>) -> u8 {
    if bytes.capacity() > 100 {
        bytes.shrink_to_fit();
        return 1;
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closures_move_the_reader() {
        assert_eq!(pairs(&[2, 1, 5, 3, 4, 1, 8, 77]), Some((vec![(1, 5), (3, 4)], 4107)));
        assert_eq!(pairs(&[2, 1, 5, 5, 4, 1, 8]), None);
        assert_eq!(pairs(&[2, 1, 5, 3]), None);
        assert_eq!(by_name(&[2, 1, 8, 9]), Some(vec![1, 8]));
        assert_eq!(by_name(&[2, 1, 9]), None);
        assert_eq!(nested(&[2, 1, 6, 0, 5]), Some(vec![vec![6], vec![]]));
    }
    #[test]
    fn what_is_read_outlasts_the_reader() {
        let bytes = [1, 4, 5, 2, 30, 31, 3, 1, 40, 1, 2, 6, 7];
        let found = tables(&bytes).unwrap();
        assert_eq!((found.first, found.last, found.count), (&[30u8, 31][..], &[6u8, 7][..], 3));
        assert!(tables(&[0, 0]).is_none() && tables(&[1, 9]).is_none() && tables(&[]).is_some());
    }
    #[test]
    fn rows_are_arrays_in_a_list() {
        assert_eq!(rows(&[0x102, 0x308]), (vec![7, 3, 1, 1, 4, 9, 3, 3, 1], 4 + 9 + 9 + 200 + 200));
        assert_eq!(rows(&[]), (vec![7], 409));
    }
    #[test]
    fn room_is_given_back() {
        let mut bytes = Vec::with_capacity(500);
        bytes.push(3);
        assert_eq!(trimmed(bytes), [3]);
        assert_eq!(trimmed(Vec::new()), []);
    }
}
