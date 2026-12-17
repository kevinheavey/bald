#![forbid(unsafe_code)]
/// The iteration order of an LLVM `StringSet` built by inserting `keys` in
/// order: buckets indexed by the low 32 bits of the XXH3 hash, linear
/// probing, starting at 16 buckets and doubling when more than 3/4 full.
pub fn string_set_order<'s>(keys: impl IntoIterator<Item = &'s str>) -> Vec<&'s str> {
    fn place<'s>(buckets: &mut [Option<(u32, &'s str)>], hash: u32, key: &'s str) -> bool {
        let mask = buckets.len() - 1;
        let mut bucket = hash as usize & mask;
        loop {
            match buckets[bucket] {
                None => {
                    buckets[bucket] = Some((hash, key));
                    return true;
                }
                Some((h, k)) if h == hash && k == key => return false,
                _ => bucket = (bucket + 1) & mask,
            }
        }
    }
    let mut buckets: Vec<Option<(u32, &str)>> = vec![None; 16];
    let mut items = 0;
    for key in keys {
        let hash = twox_hash::XxHash3_64::oneshot(key.as_bytes()) as u32;
        if place(&mut buckets, hash, key) {
            items += 1;
            if items * 4 > buckets.len() * 3 {
                let mut grown = vec![None; buckets.len() * 2];
                for &(hash, key) in buckets.iter().flatten() {
                    place(&mut grown, hash, key);
                }
                buckets = grown;
            }
        }
    }
    buckets.into_iter().flatten().map(|(_, key)| key).collect()
}
