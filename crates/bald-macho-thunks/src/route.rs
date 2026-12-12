/// The address the branch at `place` in `atom` (relocation `relocation`)
/// to `target` goes to: the target when in reach, else its thunk. The
/// branch that writes a thunk writes it even when it reaches the target.
pub fn route(
    out: &mut [u8],
    out_secs: &[OutSec],
    thunks: &BranchThunks,
    (atom, relocation): (AtomId, usize),
    place: u64,
    target: u64,
) -> Result<u64> {
    let Some(slot) = thunks.sites.get(&(atom, relocation as u32)) else {
        return Ok(target);
    };
    let section = &out_secs[slot.out_sec.index()];
    let thunk = section.addr + slot.offset;
    if slot.writes {
        let field = usize::try_from(u64::from(section.offset) + slot.offset)?;
        let bytes = (out.get_mut(field..field + THUNK_SIZE as usize))
            .context("an ARM64 branch thunk lies outside the image")?;
        bytes.copy_from_slice(&code(thunk, target)?);
    }
    let distance = i128::from(target) - i128::from(place);
    if distance & 3 == 0 && (-i128::from(REACH)..i128::from(REACH)).contains(&distance) {
        return Ok(target);
    }
    Ok(thunk)
}
