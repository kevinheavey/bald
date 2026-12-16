//! Decode at full address width to reject truncated fields.
use crate::Error;
use bald_validate_elf::Rela;
use std::ops::Range;

// AMD64 psABI, relocation types. PLT32 here binds directly to its definition.
const TPOFF64: u32 = 18;
const TPOFF32: u32 = 23;
const DTPOFF64: u32 = 17;
const DTPOFF32: u32 = 21;
const ABS64: u32 = 1;
const PC32: u32 = 2;
const PLT32: u32 = 4;
const ABS32: u32 = 10;
const ABS32S: u32 = 11;
const ABS16: u32 = 12;
const PC16: u32 = 13;
const ABS8: u32 = 14;
const PC8: u32 = 15;
const PC64: u32 = 24;
const GOT32: u32 = 3;
const GOTOFF64: u32 = 25;
const GOTPC32: u32 = 26;
const GOT64: u32 = 27;
const GOTPCREL64: u32 = 28;
const GOTPC64: u32 = 29;
const GOTPLT64: u32 = 30;
const PLTOFF64: u32 = 31;
pub const SIZE32: u32 = 32;
pub const SIZE64: u32 = 33;

pub fn slot_offset(kind: u32) -> bool {
    matches!(kind, GOT32 | GOT64 | GOTPLT64 | GOTPCREL64)
}

pub fn got_offset(kind: u32) -> bool {
    matches!(kind, GOT32 | GOTOFF64..=PLTOFF64)
}

pub fn uses_anchor(kind: u32) -> bool {
    matches!(kind, GOTPC32 | GOTPC64)
}

pub fn width(kind: u32) -> Option<usize> {
    match kind {
        ABS64 | DTPOFF64 | TPOFF64 | PC64 | SIZE64 | GOTOFF64 | GOT64 | GOTPCREL64 | GOTPC64 | GOTPLT64 | PLTOFF64 => {
            Some(8)
        }
        kind if crate::is_got(kind) || crate::tls::paired(kind) => Some(4),
        ABS16 | PC16 | crate::tls::TLSDESC_CALL => Some(2),
        ABS8 | PC8 => Some(1),
        PC32 | PLT32 | ABS32 | ABS32S | TPOFF32 | DTPOFF32 | SIZE32 | GOT32 | GOTPC32 => Some(4),
        _ => None,
    }
}

// Recover the referenced symbol address S modulo 2^64, extending narrow fields as specified by the ABI.
fn decode(kind: u32, place: u64, addend: i64, field: &[u8]) -> Option<u64> {
    let origin = place.wrapping_sub(addend as u64);
    let absolute = match kind {
        ABS64 | DTPOFF64 | TPOFF64 => u64::from_le_bytes(field.try_into().ok()?),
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
    let dynamic = got.dynamic;
    let via_tls = |r: &Rela| dynamic && crate::tls::paired(r.kind);
    check_tls((original, actual), base, relocs, got, via_tls, |_| String::new(), resolve)
}

/// Binding selects a module-local target or an imported GOT/TLS slot.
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
        let Rela { offset, mut kind, symbol, addend, .. } = *r;
        // Preserve r.kind for resolution of mixed COPY and GOT references.
        if crate::is_got(kind) && imported(r) {
            got.normalized(kind, PC32, "dynamic_got");
            kind = PC32;
        }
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
        if got.dynamic && got.anchor.is_none() && got_offset(kind) {
            return Err(E::from(Error::Unsupported(format!("dynamic relocation type {kind}"))));
        }
        let address = resolve(r)?;
        let place = base.checked_add(offset).ok_or_else(|| Error::Contradiction("field address overflow".into()))?;
        let bytes = &actual[field.clone()];
        // Z + A uses the winning input size. GNU requires an unsigned
        // word, while LLD requires a signed word. Retain the original
        // relocation type in both the inventory and diagnostics.
        let encoding = match kind {
            SIZE32 if got.gnu => ABS32,
            SIZE32 => ABS32S,
            SIZE64 => ABS64,
            _ => kind,
        };
        let observed = match kind {
            ABS8 | ABS16 | PC8 | PC16 => {
                // Bitfields can encode multiple full-width values. Check the
                // range before comparing the low bytes, even for a zero field.
                let pc = matches!(kind, PC8 | PC16);
                let value = address.wrapping_add_signed(addend).wrapping_sub(if pc { place } else { 0 }) as i64;
                let modulus = 1i64 << (size * 8);
                let bitfield = got.gnu && kind != PC8;
                let low = if bitfield { -modulus } else { -modulus / 2 };
                let high = if pc && !bitfield { modulus / 2 } else { modulus };
                ((low..high).contains(&value) && value.to_le_bytes()[..size] == *bytes).then_some(address)
            }
            GOT32 | GOTOFF64..=PLTOFF64 => {
                let anchor = got.anchor.ok_or_else(|| Error::Contradiction("missing GOT anchor".into()))?;
                got.referenced = true;
                // Decode a displacement relative to the field or the GOT base.
                // Indirect forms then need the value of an actual aligned slot.
                let origin = if matches!(kind, GOTPC32 | GOTPC64 | GOTPCREL64) { place } else { anchor };
                let pc = if size == 4 { PC32 } else { PC64 };
                let value = decode(pc, origin, addend, bytes);
                if slot_offset(kind) && !imported(r) { value.map(|slot| got.slot(slot)).transpose()? } else { value }
            }
            _ => decode(encoding, place, addend, bytes),
        };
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
