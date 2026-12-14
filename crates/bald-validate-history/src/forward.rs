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

/// Return only unambiguous strong function entries. The five-byte stub
/// must fit in its own function, even when multiple functions share a
/// section. An alias or a partially overlapping function disqualifies both.
pub fn candidates<'a>(object: &bald_validate_elf::Elf<'a>) -> Vec<bald_validate_elf::Symbol<'a>> {
    let mut functions: Vec<_> = object.symbols.iter().copied().filter(|s| s.kind == 2 && s.section != 0).collect();
    functions.sort_unstable_by_key(|s| (s.section, s.value));
    let mut limit = None;
    let mut eligible = Vec::new();
    for (i, &s) in functions.iter().enumerate() {
        let Some(section) = object.sections.get(s.section) else { continue };
        let prev = limit.unwrap_or((s.section, 0));
        let end = s.value.saturating_add(s.size.max(1));
        limit = Some(prev.max((s.section, end)));
        if s.bind == 1
            && !s.name.is_empty()
            && s.size >= 5
            && s.value.checked_add(s.size).is_some_and(|e| e <= section.size)
            && prev <= (s.section, s.value)
            && functions.get(i + 1).is_none_or(|next| (s.section, end) <= (next.section, next.value))
        {
            eligible.push(s);
        }
    }
    eligible
}
