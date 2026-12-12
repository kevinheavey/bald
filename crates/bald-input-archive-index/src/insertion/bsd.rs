fn bsd_endian(data: &[u8], little: bool) -> Option<Vec<&[u8]>> {
    let word = |at: usize| -> Option<usize> {
        let bytes = data.get(at..at.checked_add(4)?)?.try_into().ok()?;
        Some(if little { u32::from_le_bytes(bytes) } else { u32::from_be_bytes(bytes) } as usize)
    };
    let size = word(0)?;
    if size % 8 != 0 {
        return None;
    }
    let end = 4usize.checked_add(size)?;
    let strings = data.get(end.checked_add(4)?..end.checked_add(4)?.checked_add(word(end)?)?)?;
    let mut names = Vec::with_capacity(size / 8);
    // Rows may share or overlap strings, so scanning from each one can cost
    // rows × string bytes. Past a few passes' worth of scanning, look each
    // end up among the table's NULs instead.
    let (mut scanned, mut nuls) = (0usize, None::<Vec<usize>>);
    for row in (4..end).step_by(8) {
        let start = word(row)?;
        let bytes = strings.get(start..)?;
        let len = match &nuls {
            Some(nuls) => *nuls.get(nuls.partition_point(|&nul| nul < start))? - start,
            None => {
                let len = bald_byte_search::find(0, bytes)?;
                scanned += len;
                if scanned > 4 * strings.len() {
                    nuls = Some(index_nuls(strings));
                }
                len
            }
        };
        names.push(&bytes[..len]);
    }
    Some(names)
}
