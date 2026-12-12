/// Return to the scalar parser for unusual framing or a PCH end record, so
/// those streams retain the existing error and PCH-fallback order.
pub fn parse<'a>(par: &bald_par::Par, bytes: &'a [u8]) -> Result<Option<Parsed<'a>>> {
    if u32_at(bytes, 0)? != 4 {
        return Ok(None);
    }
    let bytes = &bytes[4..];
    let mut boundaries = Vec::new();
    let mut count = 0usize;
    let mut offset = 0;
    for record in record_iter(bytes) {
        let Ok(record) = record else { return Ok(None) };
        if is_precompiled_end(record) {
            return Ok(None);
        }
        if count.is_multiple_of(RECORDS) {
            boundaries.push(offset);
        }
        offset += record.len();
        count += 1;
    }
    boundaries.push(offset);
    let mut records = Box::<[Record<'_>]>::new_uninit_slice(count);
    let chunks: Vec<Vec<Reference>> = par
        .chunks_mut(&mut records, RECORDS)
        .zip(par.windows(&boundaries, 2))
        .map(|(out, range)| {
            let mut references = Vec::new();
            #[cfg(kani)]
            let mut initialized = 0;
            for (slot, input) in out.iter_mut().zip(record_iter(&bytes[range[0]..range[1]])) {
                slot.write(parse_record(input?, &mut references)?);
                #[cfg(kani)]
                {
                    initialized += 1;
                }
            }
            #[cfg(kani)]
            assert!(initialized == out.len());
            Ok(references)
        })
        .collect::<Vec<Result<_>>>()
        .into_iter()
        .collect::<Result<_>>()?;
    #[cfg(kani)]
    assert!(chunks.len() == count.div_ceil(RECORDS));
    // SAFETY: The boundary pass counted the same records in each immutable
    // range. Each successful worker wrote every slot in its chunk.
    let mut records = unsafe { records.assume_init() };
    let total: usize = chunks.iter().map(Vec::len).sum();
    u32::try_from(total).context("too many CodeView references")?;
    let mut references = Vec::with_capacity(total);
    for (records, mut chunk) in records.chunks_mut(RECORDS).zip(chunks) {
        for record in records {
            record.refs_start += references.len() as u32;
        }
        references.append(&mut chunk);
    }
    Ok(Some((records, references.into_boxed_slice())))
}
