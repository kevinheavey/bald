//! `to - from`, which a SUBTRACTOR and the UNSIGNED after it state.
use crate::{Failure, Names, field, signed32};

/// The output addresses of both ends, each a symbol or the start of a section.
/// `from_input` is that section's address in the object file, or zero for a
/// symbol: the assembler took the stored difference between places there.
#[derive(Clone, Copy)]
pub struct Ends {
    pub to: u64,
    pub from: u64,
    pub from_input: u64,
}

/// Store the difference plus the field and `explicit`. `behind` is how far
/// the field lies past `from`, if inside the same section, and else zero.
#[inline]
pub fn store<N: Names>(
    out: &mut [u8],
    at: usize,
    width: usize,
    ends: Ends,
    explicit: i64,
    behind: i128,
    to: &N,
) -> Result<(), Failure<N::Error>> {
    if width == 8 {
        let output = field::<8, _>(out, at)?;
        // The field holds it modulo 2^64, as the pair's arithmetic is defined.
        let value = value(i64::from_le_bytes(*output), ends, explicit, behind, to)?;
        *output = (value as u64).to_le_bytes();
        return Ok(());
    }
    if width != 4 {
        return Err(Failure::Width(width));
    }
    let output = field::<4, _>(out, at)?;
    let value = value(i64::from(i32::from_le_bytes(*output)), ends, explicit, behind, to)?;
    *output = signed32(value)?.to_le_bytes();
    Ok(())
}

#[inline]
fn value<N: Names>(stored: i64, ends: Ends, explicit: i64, behind: i128, to: &N) -> Result<i128, Failure<N::Error>> {
    let addend = i128::from(stored) + i128::from(explicit) + i128::from(ends.from_input);
    let from = i128::from(ends.from);
    if let Some(base) = to.section() {
        // The field folds in the target's address in the object file.
        if let Err(error) = to.reachable(addend) {
            return Err(Failure::Name(error));
        }
        return Ok(i128::from(ends.to) + addend - i128::from(base) - from);
    }
    if let Some(target) = elsewhere(addend, behind, to) {
        return Ok(i128::from(target) - behind - from);
    }
    Ok(i128::from(ends.to) + addend - from)
}

/// As for a plain pointer, a C string's symbol plus an addend that reaches
/// another string means a place in that one. The field holds that addend less
/// `behind` when `.` is written as its atom's symbol plus the offset
/// (`l_str - .` inside a descriptor), but all of it for an explicit
/// `l_str - _desc`: the object cannot tell them apart. Either reading that
/// stays in the string's own atom resolves the same without a retarget, so
/// retarget only when both leave it, reading the field as relative to its
/// place.
#[inline]
fn elsewhere<N: Names>(addend: i128, behind: i128, to: &N) -> Option<u64> {
    let target = apart(addend + behind, to)?;
    if behind != 0 && apart(addend, to).is_none() {
        return None;
    }
    Some(target)
}

#[inline]
fn apart<N: Names>(addend: i128, to: &N) -> Option<u64> {
    if addend == 0 || addend < i128::from(i64::MIN) || addend > i128::from(i64::MAX) {
        return None;
    }
    to.apart(addend as i64)
}
