fn index_at(file: &mut File, footer: &[u8], end: usize) -> Option<(Vec<u8>, usize)> {
    if footer.get(..8)? != b"BRUSEDAT" {
        return None;
    }
    let len = usize::try_from(Le::read::<u64>(footer, 8)?).ok()?;
    if !(16..=LIMIT).contains(&len) || !(len - 16).is_multiple_of(ENTRY) {
        return None;
    }
    let start = end.checked_sub(FOOTER)?.checked_sub(len)?;
    let index = read_at(file, start, len)?;
    (footer.get(16..)? == hash(&index)).then_some((index, start))
}
/// A complete footer is the publication point. Readers of a partial append
/// recover the last complete index, with a bounded backwards scan on failure.
fn latest_index(file: &mut File, len: usize) -> Option<(Vec<u8>, usize)> {
    if len < FOOTER {
        return None;
    }
    let footer = read_at(file, len - FOOTER, FOOTER)?;
    if let Some(index) = index_at(file, &footer, len) {
        return Some(index);
    }
    let mut end = len;
    loop {
        let start = end.saturating_sub(SCAN_STEP + FOOTER - 1);
        let bytes = read_at(file, start, end - start)?;
        for at in (0..=bytes.len().checked_sub(FOOTER)?).rev() {
            if &bytes[at..at + 8] == b"BRUSEDAT"
                && let Some(index) = index_at(file, &bytes[at..at + FOOTER], start + at + FOOTER)
            {
                return Some(index);
            }
        }
        if start == 0 {
            return None;
        }
        end = start + FOOTER - 1;
    }
}
