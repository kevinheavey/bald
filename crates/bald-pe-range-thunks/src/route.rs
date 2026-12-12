/// The address a branch at `site_rva` to `target_rva` goes to: the target
/// when in reach, else its thunk. The site that writes a shared thunk writes
/// it even when it reaches the target itself.
pub fn route(
    file: SharedMut<'_, u8>,
    thunks: &RangeThunks,
    outsecs: &[OutSec],
    (location, bits): (RelocationSite, u32),
    site_rva: u64,
    target_rva: u64,
) -> Result<u64> {
    let thunk = thunks.get(&location);
    let addend = thunk.map_or(0, |thunk| thunk.addend());
    let effective = target_rva.wrapping_add_signed(addend);
    if let Some(&thunk) = thunk
        && thunk.writes()
    {
        let (thunk_rva, bytes) = thunk_bytes(file, outsecs, thunk)?;
        write_arm64_range_thunk(bytes, thunk_rva, effective)?;
    }
    let delta = i64::try_from(i128::from(effective) - i128::from(site_rva))
        .map_err(|e| int_context(e, "PE ARM64 branch delta exceeds i64"))?;
    // A thunk is reserved wherever planning could not prove the branch
    // reaches (a target in another output section, or whose address was
    // not known yet), and its island may lie beyond a short TBZ or B.cond's
    // range: branch directly whenever the target is in reach.
    if delta & 3 != 0 || fits_signed(delta, bits) {
        return Ok(target_rva);
    }
    let &RangeThunk { out, off, .. } = thunk.context("ARM64 branch relocation is out of range and has no thunk")?;
    let thunk_rva = outsecs[out.index()].rva + off;
    let thunk_delta = i64::try_from(i128::from(thunk_rva) - i128::from(site_rva))
        .map_err(|e| int_context(e, "PE ARM64 range-thunk delta exceeds i64"))?;
    if !arm64_branch_offset_fits(thunk_delta, bits) {
        bail!("ARM64 range-extension thunk is out of range of its branch");
    }
    // The generic relocation writer applies the original instruction addend.
    Ok(thunk_rva.wrapping_sub_signed(addend))
}
