//! Retires a replaced input's contributions to the DWARF sections that
//! describe code without a `.debug_info` unit leading to them.
//!
//! A re-place blanks the replaced units in `.debug_info`, and new units
//! append their own contributions elsewhere. The old address-range sets,
//! name tables and line programs would otherwise stay, still naming the
//! addresses that other code now occupies: symbolizers and tools that read
//! whole sections would then attribute live code to removed functions.
use bald_failure::Failure;

pub mod freed;

/// The contribution rewritten so that it describes nothing, with the same
/// length; `Ok(None)` for sections nothing reaches except through a
/// blanked unit. An error names a section this cannot retire; the caller
/// then links in full.
pub fn retire(section: &str, bytes: &[u8]) -> Result<Option<Vec<u8>>, String> {
    let skip = match section {
        ".debug_aranges" => 0,
        // Name sets: a zero offset ends the set.
        ".debug_pubnames" | ".debug_pubtypes" | ".debug_gnu_pubnames" | ".debug_gnu_pubtypes" => 10,
        // Offsets into `.debug_str`, which the patch may reuse.
        ".debug_str_offsets" => 4,
        ".debug_line" => 0,
        // Reached only through the blanked units, or harmless.
        ".debug_info" | ".debug_str" | ".debug_line_str" | ".debug_abbrev" | ".debug_ranges" | ".debug_rnglists"
        | ".debug_loc" | ".debug_loclists" | ".debug_addr" | ".debug_macinfo" | ".debug_macro" | ".debug_types" => {
            return Ok(None);
        }
        _ => return Err(format!("{section} of a replaced input cannot be retired")),
    };
    let bad = || format!("a replaced input's {section} is malformed");
    let mut out = bytes.to_vec();
    let mut at = 0;
    while at < out.len() {
        let len = bald_binary_read::read_u32_le(&out, at).ok_or_else(bad)?;
        // 64-bit DWARF is not written for wasm32 and is left to a full link.
        let len = usize::try_from(len).ok().filter(|&l| l < 0xffff_fff0).ok_or_else(bad)?;
        let end = at.checked_add(4 + len).ok_or_else(bad)?;
        let unit = out.get_mut(at + 4..end).ok_or_else(bad)?;
        if section == ".debug_line" {
            line(unit).map_err(|_| bad())?;
        } else if section == ".debug_aranges" {
            aranges(unit).map_err(|_| bad())?;
        } else {
            unit.get_mut(skip..).ok_or_else(bad)?.fill(0);
        }
        at = end;
    }
    Ok(Some(out))
}

/// The writes retiring `contributions` (section, offset in its contents,
/// length) of an image whose sections' contents start where `contents` says.
pub fn writes<'a>(
    bytes: &[u8],
    contributions: impl Iterator<Item = (&'a str, u64, u64)>,
    contents: impl Fn(&str) -> Option<usize>,
) -> Result<Vec<(u64, Vec<u8>)>, String> {
    let mut out = Vec::new();
    for (section, offset, len) in contributions {
        let Some(start) = contents(section) else { continue };
        let at =
            usize::try_from(offset).ok().and_then(|o| o.checked_add(start)).ok_or("a contribution is out of range")?;
        let end = usize::try_from(len).ok().and_then(|l| l.checked_add(at)).ok_or("a contribution is out of range")?;
        let old = bytes.get(at..end).ok_or("a contribution is out of range")?;
        if let Some(new) = retire(section, old)?.filter(|new| new != old) {
            out.push((at as u64, new));
        }
    }
    Ok(out)
}

/// Empties an address-range set (its unit after the length): each tuple
/// becomes an empty range at the tombstone address, before the terminator.
fn aranges(unit: &mut [u8]) -> Result<(), Failure> {
    let width = usize::from(*unit.get(6).ok_or(Failure::Malformed)?);
    let tuple = width.checked_mul(2).filter(|&t| t > 0).ok_or(Failure::DoesNotFit)?;
    // Tuples start at a multiple of their size from the unit's start.
    let start = 12usize.next_multiple_of(tuple) - 4;
    let tuples = unit.get_mut(start..).ok_or(Failure::Malformed)?;
    let count = (tuples.len() / tuple).checked_sub(1).ok_or(Failure::Malformed)?;
    tuples.fill(0);
    for t in tuples.chunks_exact_mut(tuple).take(count) {
        t[..width].fill(0xff);
    }
    Ok(())
}

/// Tombstones every `DW_LNE_set_address` of a line program (its unit after
/// the length), as wasm-ld does for discarded functions, so that no row of
/// it covers an address.
fn line(unit: &mut [u8]) -> Result<(), Failure> {
    let version = bald_binary_read::read_u16_le(unit, 0).ok_or(Failure::Malformed)?;
    let mut at = if version >= 5 { 4 } else { 2 };
    let header = usize::try_from(bald_binary_read::read_u32_le(unit, at).ok_or(Failure::Malformed)?)
        .map_err(|_| Failure::DoesNotFit)?;
    at += 4;
    let program = at.checked_add(header).ok_or(Failure::DoesNotFit)?;
    // minimum_instruction_length, [maximum_operations_per_instruction],
    // default_is_stmt, line_base, line_range.
    at += if version >= 4 { 5 } else { 4 };
    let base = *unit.get(at).ok_or(Failure::Malformed)?;
    at += 1;
    let mut lengths = Vec::with_capacity(usize::from(base));
    for _ in 1..base {
        lengths.push(bald_wasm_room::uleb(unit, &mut at).ok_or(Failure::Malformed)?);
    }
    at = program;
    while at < unit.len() {
        let op = unit[at];
        at += 1;
        match op {
            0 => {
                let len = usize::try_from(bald_wasm_room::uleb(unit, &mut at).ok_or(Failure::Malformed)?)
                    .map_err(|_| Failure::DoesNotFit)?;
                let end = at.checked_add(len).ok_or(Failure::DoesNotFit)?;
                if len > 1 && unit.get(at) == Some(&2) {
                    unit.get_mut(at + 1..end).ok_or(Failure::Malformed)?.fill(0xff);
                }
                at = end;
            }
            // DW_LNS_fixed_advance_pc takes a fixed two-byte operand.
            9 => at += 2,
            op if op < base => {
                for _ in 0..lengths[usize::from(op) - 1] {
                    bald_wasm_room::uleb(unit, &mut at).ok_or(Failure::Malformed)?;
                }
            }
            _ => {}
        }
    }
    (at == unit.len()).then_some(()).ok_or(Failure::Malformed)
}

#[cfg(test)]
mod tests {
    use super::retire;

    fn unit(body: &[u8]) -> Vec<u8> {
        let mut out = u32::try_from(body.len()).unwrap().to_le_bytes().to_vec();
        out.extend_from_slice(body);
        out
    }

    #[test]
    fn aranges_keep_their_header_and_lose_their_tuples() {
        let body = [2, 0, 9, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0x33, 0, 0, 0, 0x14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let out = retire(".debug_aranges", &unit(&body)).unwrap().unwrap();
        assert_eq!(out[4..16], body[..12]);
        assert_eq!(out[16..], [0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn line_programs_tombstone_their_addresses_only() {
        // DWARF 4 header: version, header_length, min_inst, max_ops,
        // default_is_stmt, line_base, line_range, opcode_base 10 and the
        // nine standard lengths, then empty directory and file tables.
        let mut body = vec![4, 0, 17, 0, 0, 0, 1, 1, 1, 0xfb, 14, 10, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0];
        let program = [
            0, 5, 2, 0x33, 0, 0, 0, // set_address 0x33
            5, 7, // set_column 7
            9, 4, 0,    // fixed_advance_pc 4
            0x20, // special
            2, 4, // advance_pc
            0, 1, 1, // end_sequence
            0, 5, 2, 0x50, 0, 0, 0,
        ];
        body.extend(program);
        let out = retire(".debug_line", &unit(&body)).unwrap().unwrap();
        let mut expected = unit(&body);
        let start = expected.len() - program.len();
        expected[start + 3..start + 7].fill(0xff);
        expected[start + 21..start + 25].fill(0xff);
        assert_eq!(out, expected);
    }

    #[test]
    fn unknown_sections_and_truncated_units_are_refused() {
        assert!(retire(".debug_names", &unit(&[5, 0, 0, 0])).is_err());
        assert!(retire(".debug_pubnames", &[3, 0, 0, 0, 1]).is_err());
        assert_eq!(retire(".debug_ranges", &[1, 2, 3]), Ok(None));
    }
}
