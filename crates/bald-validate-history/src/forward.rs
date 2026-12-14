//! Preserve the identity of a function across successive moves.
use bald_validate_elf::Rela;

pub enum JumpError {
    Overflow,
    WrongBody,
}

/// The previous lookup follows the prior accepted jump, if any. The
/// current lookup returns the name and whether the body moved.
pub fn checked_jump<'a, 'b, T: Eq + ?Sized + 'a + 'b>(
    site: u64,
    ibt: bool,
    bytes: [u8; 4],
    old_jump: Option<u64>,
    previous: impl FnOnce(u64) -> Option<&'a T>,
    current: impl FnOnce(u64) -> Option<(&'b T, bool)>,
) -> Result<u64, JumpError> {
    let target = site
        .checked_add(if ibt { 9 } else { 5 })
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

/// A strong entry can have multiple names. Local names have no
/// cross-file meaning, even if two translation units use the same spelling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Identity {
    Global(Vec<Vec<u8>>),
    Local { file: usize, section: usize, label: Vec<u8>, offset: u64, name: Vec<u8> },
}

impl Identity {
    pub fn exports(&self) -> &[Vec<u8>] {
        match self {
            Self::Global(names) => names,
            Self::Local { .. } => &[],
        }
    }
}

/// An entry needs five bytes of its own. Group exact aliases before
/// checking the ranges to either side. Partial overlaps and weak winners
/// cannot identify a forwarding slot.
pub fn candidates<'a>(
    file: usize,
    object: &bald_validate_elf::Elf<'a>,
) -> Vec<(bald_validate_elf::Symbol<'a>, Identity)> {
    let mut functions: Vec<_> = object.symbols.iter().copied().filter(|s| s.kind == 2 && s.section != 0).collect();
    functions.sort_unstable_by_key(|s| (s.section, s.value, s.name));
    let mut remaining = functions.as_slice();
    let mut limit = None;
    let mut eligible = Vec::new();
    while let Some(&s) = remaining.first() {
        let count = remaining.partition_point(|a| (a.section, a.value) == (s.section, s.value));
        let group = &remaining[..count];
        remaining = &remaining[count..];
        let Some(section) = object.sections.get(s.section) else { continue };
        let prev = limit.unwrap_or((s.section, 0));
        let end = group.iter().map(|a| s.value.saturating_add(a.size.max(1))).max().unwrap();
        limit = Some(prev.max((s.section, end)));
        if s.size < 5
            || s.value.checked_add(s.size).is_none_or(|e| e > section.size)
            || prev > (s.section, s.value)
            || remaining.first().is_some_and(|next| (s.section, end) > (next.section, next.value))
            || group.iter().any(|a| a.name.is_empty() || (a.size, a.vis, a.bind) != (s.size, s.vis, s.bind))
        {
            continue;
        }
        let identity = match s.bind {
            1 if group.windows(2).all(|w| w[0].name != w[1].name) => {
                Identity::Global(group.iter().map(|a| a.name.to_vec()).collect())
            }
            0 if count == 1 => Identity::Local {
                file,
                section: s.section,
                label: section.name.to_vec(),
                offset: s.value,
                name: s.name.to_vec(),
            },
            _ => continue,
        };
        eligible.push((s, identity));
    }
    eligible
}
