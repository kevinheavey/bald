//! `to - from`, which a SUBTRACTOR and the UNSIGNED after it state.
use crate::section::Link;
use crate::{Failure, Names, field, signed32};
use bald_macho_types::RelocationInfo;

/// The output addresses of both ends, each a symbol or the start of a section.
/// `from_input` is that section's address in the object file, or zero for a
/// symbol: the assembler took the stored difference between places there.
#[derive(Clone, Copy)]
pub struct Ends {
    pub to: u64,
    pub from: u64,
    pub from_input: u64,
}

/// Store the difference plus the field and `explicit` where the first entry,
/// `from`, says.
#[inline]
pub fn store<E, N: Names<Error = E>, L: Link<N, E>>(
    out: &mut [u8],
    link: L,
    from: RelocationInfo,
    to: RelocationInfo,
    ends: Ends,
    explicit: i64,
    names: &N,
) -> Result<(), Failure<E>> {
    let (at, width) = (from.r_address as usize, from.field_width());
    if width == 8 {
        let output = field::<8, _>(out, at)?;
        // The field holds it modulo 2^64, as the pair's arithmetic is defined.
        let value = value(i64::from_le_bytes(*output), link, from, to, ends, explicit, names)?;
        *output = (value as u64).to_le_bytes();
        return Ok(());
    }
    if width != 4 {
        return Err(Failure::Width(width));
    }
    let output = field::<4, _>(out, at)?;
    let value = value(i64::from(i32::from_le_bytes(*output)), link, from, to, ends, explicit, names)?;
    *output = signed32(value)?.to_le_bytes();
    Ok(())
}

#[inline]
fn value<E, N: Names<Error = E>, L: Link<N, E>>(
    stored: i64,
    link: L,
    from: RelocationInfo,
    to: RelocationInfo,
    ends: Ends,
    explicit: i64,
    names: &N,
) -> Result<i128, Failure<E>> {
    let addend = i128::from(stored) + i128::from(explicit) + i128::from(ends.from_input);
    if let Some(base) = names.section() {
        // The field folds in the target's address in the object file.
        if let Err(error) = names.reachable(addend) {
            return Err(Failure::Name(error));
        }
        return Ok(i128::from(ends.to) + addend - i128::from(base) - i128::from(ends.from));
    }
    let end = apart(link, from, to, addend).unwrap_or(i128::from(ends.to) + addend);
    Ok(end - i128::from(ends.from))
}

/// As for a plain pointer, a C string's symbol plus an addend that reaches
/// another string means a place in that one.
#[inline]
fn apart<E, N, L: Link<N, E>>(link: L, from: RelocationInfo, to: RelocationInfo, addend: i128) -> Option<i128> {
    if addend == 0 || addend < i128::from(i64::MIN) || addend > i128::from(i64::MAX) {
        return None;
    }
    link.apart(from, to, addend as i64)
}
