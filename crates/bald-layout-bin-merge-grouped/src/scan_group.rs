fn scan_group(
    files: &[FileRef<'_>],
    merge_inputs: &[InputSectionId],
    inputs: std::ops::Range<usize>,
) -> Result<Option<Group>> {
    let mut shards: Vec<Vec<Rec>> = (0..SHARDS).map(|_| Vec::new()).collect();
    let mut meta = Vec::new();
    let mut counts = Vec::with_capacity(inputs.len());
    let mut too_long = false;
    for input in inputs {
        let section = merge_inputs[input];
        let (mut fragment, mut in_off) = (0u32, 0u32);
        for_each_fragment(files[section.file().index()], section.section(), true, |h, h2, len| {
            let shard = shard_of::<SHARDS>(h);
            too_long |= len > MAX_LEN;
            meta.push(len << SHARD_BITS | shard as u32);
            shards[shard].push(Rec { h, h2, len, in_off, input: input as u32, fragment });
            fragment += 1;
            in_off = in_off.wrapping_add(len);
        })?;
        counts.push(fragment);
    }
    Ok((!too_long).then_some(Group { shards, meta, counts }))
}
