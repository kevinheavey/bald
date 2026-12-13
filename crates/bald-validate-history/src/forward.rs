//! Preserve the identity of a function across successive moves.
use bald_validate_elf::Rela;

pub enum JumpError {
    Overflow,
    WrongBody,
}

/// The previous lookup follows the prior accepted jump, if any. The
/// current lookup returns the name and whether the body moved.
pub fn checked_jump<'a, 'b>(
    site: u64,
    bytes: [u8; 4],
    old_jump: Option<u64>,
    previous: impl FnOnce(u64) -> Option<&'a [u8]>,
    current: impl FnOnce(u64) -> Option<(&'b [u8], bool)>,
) -> Result<u64, JumpError> {
    let target = site
        .checked_add(5)
        .and_then(|next| next.checked_add_signed(i32::from_le_bytes(bytes).into()))
        .ok_or(JumpError::Overflow)?;
    match (previous(old_jump.unwrap_or(site)), current(target)) {
        (Some(before), Some((after, true))) if before == after => Ok(target),
        _ => Err(JumpError::WrongBody),
    }
}

/// Only a decoded direct call or jump may keep a verified old entry.
pub fn route(
    r: &Rela,
    canonical: u64,
    direct: impl FnOnce(u64) -> Option<u64>,
    jump: impl FnOnce(u64) -> Option<u64>,
) -> u64 {
    if (r.kind, r.addend) == (4, -4)
        && let Some(via) = direct(r.offset)
        && jump(via) == Some(canonical)
    {
        return via;
    }
    canonical
}
