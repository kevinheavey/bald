//! Verify the meaning of the observed bytes. Decoding at full address width
//! rules out a truncated field even when its low bytes look correct.
use crate::Error;
use bald_validate_elf::Rela;
use std::ops::Range;

// AMD64 psABI, relocation types. PLT32 here binds directly to its definition.
const TPOFF64: u32 = 18;
const TPOFF32: u32 = 23;
const DTPOFF32: u32 = 21;
const ABS64: u32 = 1;
const PC32: u32 = 2;
const PLT32: u32 = 4;
const ABS32: u32 = 10;
const ABS32S: u32 = 11;
const PC64: u32 = 24;

pub fn width(kind: u32) -> Option<usize> {
    match kind {
        ABS64 | TPOFF64 | PC64 => Some(8),
        kind if crate::is_got(kind) || crate::tls::paired(kind) => Some(4),
        crate::tls::TLSDESC_CALL => Some(2),
        PC32 | PLT32 | ABS32 | ABS32S | TPOFF32 | DTPOFF32 => Some(4),
        _ => None,
    }
}

// Recover the referenced symbol address S modulo 2^64, extending narrow fields as specified by the ABI.
fn decode(kind: u32, place: u64, addend: i64, field: &[u8]) -> Option<u64> {
    // P - A is the next instruction address for a direct call (A = -4).
    let origin = place.wrapping_sub(addend as u64);
    let absolute = match kind {
        ABS64 | TPOFF64 => u64::from_le_bytes(field.try_into().ok()?),
        ABS32 => u64::from(u32::from_le_bytes(field.try_into().ok()?)),
        ABS32S | TPOFF32 | DTPOFF32 => i64::from(i32::from_le_bytes(field.try_into().ok()?)) as u64,
        PC64 => return Some(origin.wrapping_add(u64::from_le_bytes(field.try_into().ok()?))),
        PC32 | PLT32 => return Some(origin.wrapping_add_signed(i64::from(i32::from_le_bytes(field.try_into().ok()?)))),
        _ => return None,
    };
    Some(absolute.wrapping_sub(addend as u64))
}

// Each sorted RELA consumes an unchanged run and exactly one relocation field.
fn spans(cursor: usize, offset: u64, width: usize, len: usize) -> Option<(Range<usize>, Range<usize>)> {
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(width)?;
    (cursor <= start && end <= len).then_some((cursor..start, start..end))
}

fn unchanged(original: &[u8], actual: &[u8], mut run: Range<usize>) -> Result<(), Error> {
    if let Some(i) = run.find(|&i| original[i] != actual[i]) {
        return Err(Error::Contradiction(format!(
            "unrelocated byte at {i:#x} expected {:#04x}, found {:#04x}",
            original[i], actual[i]
        )));
    }
    Ok(())
}

/// Check one contribution against all its input relocations in offset order.
pub fn check<E: From<Error>>(
    original: &[u8],
    actual: &[u8],
    base: u64,
    relocs: &[Rela],
    got: &mut crate::Table<'_>,
    resolve: impl FnMut(&Rela) -> Result<u64, E>,
) -> Result<usize, E> {
    let dynamic = got.dynamic_tls;
    check_tls((original, actual), base, relocs, got, |_| dynamic, |_| String::new(), resolve)
}

/// In a PIE, an inter-module TLS reference addresses a GOT slot,
/// while a reference to its own module can use the fixed TP offset.
/// The caller determines this from binding before reading any field.
pub fn check_tls<E: From<Error>>(
    (original, actual): (&[u8], &[u8]),
    base: u64,
    relocs: &[Rela],
    got: &mut crate::Table<'_>,
    imported: impl Fn(&Rela) -> bool,
    explain: impl Fn(&Rela) -> String,
    mut resolve: impl FnMut(&Rela) -> Result<u64, E>,
) -> Result<usize, E> {
    if original.len() != actual.len() {
        return Err(E::from(Error::Contradiction("contribution length changed".into())));
    }
    let mut cursor = 0;
    let mut checked = 0;
    let mut code = crate::instruction::Code::new(original);
    let mut rows = relocs.iter();
    while let Some(r) = rows.next() {
        let Rela { offset, kind, symbol, addend, .. } = *r;
        if crate::is_got(kind) || crate::tls::paired(kind) {
            let insn = if crate::tls::paired(kind) {
                let call = rows.next().ok_or_else(|| Error::Unsupported("missing paired TLS call".into()))?;
                let dynamic = imported(r);
                let span = crate::tls::check(&mut code, actual, base, r, call, dynamic, resolve(r)?)?;
                got.record(kind, if dynamic { "initial_exec" } else { "local_exec" });
                got.record(call.kind, "tls_pair_call");
                checked += 1;
                got.helper_removed |= call.kind == 41;
                got.local_exec();
                span
            } else {
                got.check_next(&mut code, actual, base, r, resolve(r)?)?
            };
            if insn.start < cursor || insn.end > original.len() || insn.is_empty() {
                return Err(E::from(Error::Unsupported("overlapping or truncated GOT instruction".into())));
            }
            unchanged(original, actual, cursor..insn.start)?;
            cursor = insn.end;
            checked += 1;
            continue;
        }
        let Some(size) = width(kind) else {
            return Err(E::from(Error::Unsupported(format!("relocation type {kind} at {offset:#x}"))));
        };
        let Some((run, field)) = spans(cursor, offset, size, original.len()) else {
            return Err(E::from(Error::Unsupported(format!("overlapping or out-of-bounds relocation at {offset:#x}"))));
        };
        unchanged(original, actual, run)?;
        let address = resolve(r)?;
        let place = base.checked_add(offset).ok_or_else(|| Error::Contradiction("field address overflow".into()))?;
        let bytes = &actual[field.clone()];
        let observed = decode(kind, place, addend, bytes);
        if observed != Some(address) {
            let target = observed.map_or_else(|| "undecodable".into(), |a| format!("{a:#x}"));
            return Err(E::from(Error::Contradiction(format!(
                "relocation type {kind} at {offset:#x} (VA {place:#x}), symbol {symbol}, addend {addend}, \
                 expected target {address:#x}, found bytes {bytes:02x?} (target {target}){}",
                explain(r)
            ))));
        }
        got.record(kind, "field");
        cursor = field.end;
        checked += 1;
    }
    unchanged(original, actual, cursor..original.len())?;
    Ok(checked)
}

#[cfg(kani)]
#[kani::proof]
fn decoded_pc32_iff_exact_signed_field() {
    let (symbol, place, addend, observed): (u64, u64, i64, u32) = kani::any();
    let kind = if kani::any() { PC32 } else { PLT32 };
    let field = observed.to_le_bytes();
    assert!(width(kind) == Some(field.len()));
    let target = decode(kind, place, addend, &field).unwrap();
    let wide = i128::from(symbol) + i128::from(addend) - i128::from(place);
    let bits = wide as u64;
    let fits = i32::try_from(bits as i64).is_ok();
    let accepted = target == symbol;
    assert!(accepted == (fits && observed == bits as u32));
    if accepted && addend == -4 {
        assert!(place.wrapping_add(4).wrapping_add_signed(i64::from(observed as i32)) == symbol);
    }
    kani::cover!(accepted && kind == PLT32 && addend == -4 && observed == 0x8000_0000, "backward call at limit");
    kani::cover!(!fits && observed == bits as u32, "truncated displacement refused");
}

#[cfg(kani)]
#[kani::proof]
fn narrow_absolute_fields_require_the_abi_extension() {
    let (symbol, place, addend, observed): (u64, u64, i64, u32) = kani::any();
    let kind = match kani::any::<u8>() {
        0 => ABS32,
        1 => ABS32S,
        2 => TPOFF32,
        _ => DTPOFF32,
    };
    let field = observed.to_le_bytes();
    assert!(width(kind) == Some(field.len()));
    let accepted = decode(kind, place, addend, &field) == Some(symbol);
    // Evaluate S + A first, then check whether the field fits after ELF64 wraparound.
    let bits = (i128::from(symbol) + i128::from(addend)) as u64;
    let fits = if kind == ABS32 { u32::try_from(bits).is_ok() } else { i32::try_from(bits as i64).is_ok() };
    assert!(accepted == (fits && observed == bits as u32));
    kani::cover!(accepted && kind == ABS32 && bits == u64::from(u32::MAX), "unsigned maximum");
    kani::cover!(accepted && kind == ABS32S && bits == i32::MIN as u64, "signed minimum");
    kani::cover!(!fits && kind == TPOFF32 && bits == 1 << 31 && observed == bits as u32, "positive TP overflow");
    kani::cover!(accepted && kind == DTPOFF32 && addend == i64::MIN, "minimum addend");
}

#[cfg(kani)]
#[kani::proof]
fn full_width_fields_match_the_forward_expression() {
    let (symbol, place, addend, observed): (u64, u64, i64, u64) = kani::any();
    let kind = match kani::any::<u8>() {
        0 => ABS64,
        1 => PC64,
        _ => TPOFF64,
    };
    let field = observed.to_le_bytes();
    assert!(width(kind) == Some(field.len()));
    let accepted = decode(kind, place, addend, &field) == Some(symbol);
    let expected = i128::from(symbol) + i128::from(addend) - if kind == PC64 { i128::from(place) } else { 0 };
    assert!(accepted == (observed == expected as u64));
    kani::cover!(accepted && kind == PC64 && expected < i128::from(i64::MIN), "backwards across zero");
    kani::cover!(accepted && kind == ABS64 && expected > i128::from(u64::MAX), "overflow at top of address space");
    kani::cover!(accepted && kind == TPOFF64 && addend == i64::MAX, "maximum addend");
}

#[cfg(kani)]
#[kani::proof]
fn two_fields_partition_every_byte() {
    let (a, b, len, probe): (u64, u64, usize, usize) = kani::any();
    let x = if kani::any() { 8 } else { 4 };
    let y = if kani::any() { 8 } else { 4 };
    let result = spans(0, a, x, len)
        .and_then(|(prefix, first)| spans(first.end, b, y, len).map(|(gap, second)| (prefix, first, gap, second)));
    let first_end = u128::from(a) + x as u128;
    let last_end = u128::from(b) + y as u128;
    assert!(result.is_some() == (first_end <= u128::from(b) && last_end <= len as u128));
    if let Some((prefix, first, gap, second)) = result {
        let suffix = second.end..len;
        let in_field = u8::from(first.contains(&probe)) + u8::from(second.contains(&probe));
        let copied =
            u8::from(prefix.contains(&probe)) + u8::from(gap.contains(&probe)) + u8::from(suffix.contains(&probe));
        assert!(in_field + copied == u8::from(probe < len));
        assert!(first.start as u64 == a && first.end as u128 == first_end);
        assert!(second.start as u64 == b && second.end as u128 == last_end);
        kani::cover!(first.end == second.start && suffix.is_empty(), "adjacent fields at end");
    }
    kani::cover!(a <= b && first_end > u128::from(b) && last_end <= len as u128, "overlap refused");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(offset: u64, kind: u32, symbol: usize, addend: i64) -> Rela {
        Rela { section: 1, offset, kind, symbol, addend }
    }

    #[test]
    fn field_boundaries_with_extreme_addends() {
        let min = i128::from(i32::MIN);
        let max = i128::from(i32::MAX);
        let unsigned = i128::from(u32::MAX);
        for kind in [ABS32, ABS32S, PC32, PLT32, DTPOFF32, TPOFF32, ABS64, PC64, TPOFF64] {
            let full = matches!(kind, ABS64 | PC64 | TPOFF64);
            let width = if full { 8 } else { 4 };
            for place in [0, u64::MAX - 8] {
                let p = if matches!(kind, PC32 | PLT32 | PC64) { i128::from(place) } else { 0 };
                for addend in [i64::MIN, -4, 0, i64::MAX] {
                    let rows = [row(0, kind, 1, addend)];
                    for value in [min - 1, min, -1, 0, max, max + 1, unsigned, unsigned + 1] {
                        let symbol = (value + p - i128::from(addend)) as u64;
                        let bytes = (value as u64).to_le_bytes();
                        let check_target = |address| {
                            check::<Error>(
                                &[0; 8][..width],
                                &bytes[..width],
                                place,
                                &rows,
                                &mut Default::default(),
                                |_| Ok(address),
                            )
                        };
                        let fits = full
                            || if kind == ABS32 {
                                (0..=unsigned).contains(&value)
                            } else {
                                (min..=max).contains(&value)
                            };
                        if fits {
                            assert_eq!(check_target(symbol), Ok(1));
                            assert!(matches!(check_target(symbol ^ (1 << 63)), Err(Error::Contradiction(_))));
                        } else {
                            assert!(matches!(check_target(symbol), Err(Error::Contradiction(_))));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn adjacent_fields_and_copied_bytes_are_all_checked() {
        let rows = [row(1, PLT32, 1, -4), row(5, ABS64, 2, 3), row(14, PC64, 2, -1)];
        let mut original = [0x90; 23];
        original[0] = 0xe8;
        let mut actual = original;
        actual[1..5].copy_from_slice(&(-5i32).to_le_bytes());
        actual[5..13].copy_from_slice(&0x2003u64.to_le_bytes());
        actual[14..22].copy_from_slice(&0xff1u64.to_le_bytes());
        let test = |image: &[u8], fields: &[Rela]| {
            check::<Error>(&original, image, 0x1000, fields, &mut Default::default(), |r| Ok(r.symbol as u64 * 0x1000))
        };
        assert!(matches!(test(&actual, &rows), Ok(3)));
        for i in 0..actual.len() {
            actual[i] ^= 1;
            assert!(matches!(test(&actual, &rows), Err(Error::Contradiction(_))));
            actual[i] ^= 1;
        }
        assert!(matches!(test(&actual, &rows[..2]), Err(Error::Contradiction(_))));
        for bad in [row(1, PLT32, 1, -4), row(4, PC32, 1, 0), row(u64::MAX, PC64, 1, 0), row(5, 0xff, 1, 0)] {
            assert!(matches!(test(&actual, &[rows[0], bad]), Err(Error::Unsupported(_))));
        }
    }
}
