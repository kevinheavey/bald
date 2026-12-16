/// Scan `merge_inputs` in groups. `None` when a fragment is too long for the
/// per-fragment word, which the per-section route then handles.
///
/// A group's records are gathered in input order in this worker's scratch
/// (its capacity kept from group to group), then placed shard by shard in
/// one exactly sized vector: per-shard vectors doubling as they filled made
/// ~27 MB of copies and fresh pages on ruff.
fn scan_group(
    files: &[FileRef<'_>],
    merge_inputs: &[InputSectionId],
    inputs: std::ops::Range<usize>,
) -> Result<Option<Group>> {
    std::thread_local! {
        static SCRATCH: std::cell::RefCell<Vec<Rec>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    SCRATCH.with(|scratch| {
        let mut scratch = scratch.borrow_mut();
        scratch.clear();
        let mut counts = Vec::with_capacity(inputs.len());
        let mut too_long = false;
        for input in inputs {
            let section = merge_inputs[input];
            let (mut fragment, mut in_off) = (0u32, 0u32);
            for_each_fragment(files[section.file().index()], section.section(), true, |h, h2, len| {
                too_long |= len > MAX_LEN;
                scratch.push(Rec { h, h2, len, in_off, input: input as u32, fragment });
                fragment += 1;
                in_off = in_off.wrapping_add(len);
            })?;
            counts.push(fragment);
        }
        Ok((!too_long).then(|| Group::sorted(&scratch, counts)))
    })
}
