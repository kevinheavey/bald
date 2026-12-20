//! Verify reachability of every symbol in one walk per hash table.
//! No lookup can traverse a chain twice, even on malformed inputs.

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

pub fn sysv(name: &[u8]) -> u32 {
    name.iter().fold(0u32, |hash, &byte| {
        let next = (hash << 4).wrapping_add(u32::from(byte));
        (next ^ ((next & 0xf000_0000) >> 24)) & 0x0fff_ffff
    })
}

fn gnu(name: &[u8]) -> u32 {
    name.iter().fold(5381u32, |hash, &byte| hash.wrapping_mul(33).wrapping_add(u32::from(byte)))
}

pub fn check_sysv<'a>(bytes: &[u8], symbols: usize, name: impl Fn(usize) -> &'a [u8]) -> Result<(), &'static str> {
    let (records, tail) = bytes.as_chunks::<4>();
    let [nbucket, nchain, words @ ..] = records else { return Err("short SysV hash") };
    let buckets = word(nbucket) as usize;
    let count = word(nchain) as usize;
    if !tail.is_empty()
        || buckets == 0
        || count == 0
        || count != symbols
        || words.len().checked_sub(buckets) != Some(count)
    {
        return Err("invalid SysV hash dimensions");
    }
    let (heads, next) = words.split_at(buckets);
    if word(&next[0]) != 0 {
        return Err("invalid SysV hash null chain");
    }
    let mut reached = vec![false; count];
    for (bucket, head) in heads.iter().enumerate() {
        visit_sysv(bucket, buckets, head, next, &mut reached, &name)?;
    }
    complete_sysv(&reached)
}

fn visit_sysv<'a>(
    bucket: usize,
    buckets: usize,
    head: &[u8; 4],
    next: &[[u8; 4]],
    reached: &mut [bool],
    name: &impl Fn(usize) -> &'a [u8],
) -> Result<(), &'static str> {
    let count = next.len();
    let mut row = word(head) as usize;
    while row != 0 {
        if row >= count || reached[row] {
            return Err("invalid or repeated SysV hash row");
        }
        if sysv(name(row)) as usize % buckets != bucket {
            return Err("SysV hash cannot find symbol");
        }
        reached[row] = true;
        row = word(&next[row]) as usize;
    }
    Ok(())
}

fn complete_sysv(reached: &[bool]) -> Result<(), &'static str> {
    if reached[1..].contains(&false) { Err("unreachable SysV hash symbol") } else { Ok(()) }
}

/// Verify a contiguous suffix of the dynamic symbol table. The name
/// callback receives actual wire row indices, including the offset.
pub fn check_gnu<'a>(
    bytes: &[u8],
    rows: std::ops::Range<usize>,
    name: impl Fn(usize) -> &'a [u8],
) -> Result<(), &'static str> {
    let (records, tail) = bytes.as_chunks::<4>();
    let [nbucket, offset, bloom_size, shift, words @ ..] = records else { return Err("short GNU hash") };
    let buckets = word(nbucket) as usize;
    let size = word(bloom_size) as usize;
    let shift = word(shift);
    let count = rows.end.saturating_sub(rows.start);
    if !tail.is_empty()
        || buckets == 0
        || rows.start == 0
        || word(offset) as usize != rows.start
        || !size.is_power_of_two()
        || shift >= 32
        || size.checked_mul(2).and_then(|n| n.checked_add(buckets)).and_then(|n| n.checked_add(count))
            != Some(words.len())
    {
        return Err("invalid GNU hash dimensions");
    }
    let bloom = &bytes[16..16 + size * 8];
    let (heads, chains) = words[size * 2..].split_at(buckets);
    let mut reached = vec![false; count];
    let table = GnuTable { buckets, first: rows.start, shift, size, bloom, chains };
    for (bucket, head) in heads.iter().enumerate() {
        table.visit(bucket, head, &mut reached, &name)?;
    }
    complete_gnu(&reached)
}

#[derive(Clone, Copy)]
struct GnuTable<'a> {
    buckets: usize,
    first: usize,
    shift: u32,
    size: usize,
    bloom: &'a [u8],
    chains: &'a [[u8; 4]],
}

impl GnuTable<'_> {
    fn visit<'a>(
        self,
        bucket: usize,
        head: &[u8; 4],
        reached: &mut [bool],
        name: &impl Fn(usize) -> &'a [u8],
    ) -> Result<(), &'static str> {
        let Self { buckets, first, shift, size, bloom, chains } = self;
        let row = word(head) as usize;
        if row == 0 {
            return Ok(());
        }
        let mut index = row.checked_sub(first).ok_or("GNU bucket precedes hashed rows")?;
        loop {
            if index >= reached.len() || reached[index] {
                return Err("invalid or repeated GNU hash chain index");
            }
            let hash = gnu(name(first + index));
            let chain = word(&chains[index]);
            if hash as usize % buckets != bucket || chain >> 1 != hash >> 1 {
                return Err("GNU hash cannot find symbol");
            }
            let mask = (1u64 << (hash % 64)) | (1u64 << ((hash >> shift) % 64));
            let offset = (hash as usize / 64 % size) * 8;
            if long(&bloom[offset..]) & mask != mask {
                return Err("GNU bloom filter excludes symbol");
            }
            reached[index] = true;
            if chain & 1 != 0 {
                break;
            }
            index += 1;
        }
        Ok(())
    }
}

fn complete_gnu(reached: &[bool]) -> Result<(), &'static str> {
    if reached.contains(&false) { Err("unreachable GNU hash symbol") } else { Ok(()) }
}
