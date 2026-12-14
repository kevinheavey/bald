/// A later placement must respect this contribution unless its table
/// owns the ordering.
#[inline(always)]
fn publish_suffix(
    runs: &mut bald_pe_incr_suffix_order::Runs,
    groups: &[Vec<u8>],
    owner: u32,
    out: u32,
    section: (&[u8], u32),
    off: u64,
    size: u64,
) -> Result<(), String> {
    if bald_pe_incr_ordered_state::tracked_group(section.0, groups).is_none() {
        bald_pe_incr_suffix_order::place(runs, owner, out, section, off, off + size)?;
    }
    Ok(())
}
