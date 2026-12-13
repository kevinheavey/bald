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
    }
    if reached[1..].contains(&false) {
        return Err("unreachable SysV hash symbol");
    }
    Ok(())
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
    if !tail.is_empty()
        || buckets == 0
        || rows.start == 0
        || word(offset) as usize != rows.start
        || !size.is_power_of_two()
        || shift >= 32
        || size.checked_mul(2).and_then(|n| n.checked_add(buckets)).and_then(|n| n.checked_add(rows.len()))
            != Some(words.len())
    {
        return Err("invalid GNU hash dimensions");
    }
    let bloom = &bytes[16..16 + size * 8];
    let (heads, chains) = words[size * 2..].split_at(buckets);
    let mut reached = vec![false; rows.len()];
    for (bucket, head) in heads.iter().enumerate() {
        let row = word(head) as usize;
        if row == 0 {
            continue;
        }
        let mut index = row.checked_sub(rows.start).ok_or("GNU bucket precedes hashed rows")?;
        loop {
            if index >= rows.len() || reached[index] {
                return Err("invalid or repeated GNU hash chain index");
            }
            let hash = gnu(name(rows.start + index));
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
    }
    if reached.contains(&false) {
        return Err("unreachable GNU hash symbol");
    }
    Ok(())
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn sysv_single_bucket_reaches_both_rows_exactly_once() {
    // All possible heads and links for two exported symbols, including
    // out-of-range indices and cycles. There are exactly two valid orders.
    let (head, a, b): (u32, u32, u32) = kani::any();
    let mut bytes = [0; 24];
    bytes[0] = 1;
    bytes[4] = 3;
    bytes[8..12].copy_from_slice(&head.to_le_bytes());
    bytes[16..20].copy_from_slice(&a.to_le_bytes());
    bytes[20..].copy_from_slice(&b.to_le_bytes());
    let accepted = check_sysv(&bytes, 3, |row| if row == 1 { b"a" } else { b"c" }).is_ok();
    assert!(accepted == matches!((head, a, b), (1, 2, 0) | (2, 0, 1)));
    kani::cover!(accepted && head == 2, "reverse order");
    kani::cover!(!accepted && head == 1 && a == 2 && b == 1, "cycle");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn gnu_single_bucket_requires_both_bloom_probes_and_exact_chains() {
    let (bloom, head, first, last): (u64, u32, u32, u32) = kani::any();
    let mut bytes = [0; 36];
    bytes[0] = 1;
    bytes[4] = 1;
    bytes[8] = 1;
    bytes[12] = 6;
    bytes[16..24].copy_from_slice(&bloom.to_le_bytes());
    bytes[24..28].copy_from_slice(&head.to_le_bytes());
    bytes[28..32].copy_from_slice(&first.to_le_bytes());
    bytes[32..].copy_from_slice(&last.to_le_bytes());
    let accepted = check_gnu(&bytes, 1..3, |row| if row == 1 { b"a" } else { b"c" }).is_ok();
    // gnu_hash("a") = 177670 and gnu_hash("c") = 177672.
    // The second bloom probes collide at bit 24, the first do not.
    let probes = (1 << 6) | (1 << 8) | (1 << 24);
    assert!(accepted == (head == 1 && first == 177670 && last == 177673 && bloom & probes == probes));
    kani::cover!(accepted && bloom == probes, "minimum bloom");
    kani::cover!(!accepted && head == 1 && first == 177670 && last == 177673 && bloom == 0, "missing bloom");
}
