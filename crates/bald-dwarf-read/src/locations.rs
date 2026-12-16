use bald_binary_read::endian::Endian;

/// Width of an address in a DWARF location list.
#[derive(Clone, Copy)]
pub enum AddressWidth {
    Bits32 = 4,
    Bits64 = 8,
}

/// Repair a GNU zero tombstone only when another row in the same input list
/// survives. Effective relocations (excluding NONE) distinguish a zero-valued
/// entry from a real terminator.
/// Wholly dead lists keep GNU's zero termination; explicit policies are handled
/// by the caller. Invalid lists and ambiguous relocated zero bases are left untouched.
pub fn preserve_live_rows<I: Clone + Iterator<Item = u64>>(
    source: &[u8],
    output: &mut [u8],
    width: AddressWidth,
    big: bool,
    relocations: I,
) -> Option<usize> {
    if output.len() < source.len() {
        return None;
    }
    let order = if big { Endian::Big } else { Endian::Little };
    if !relocations.clone().is_sorted() {
        let mut offsets: Vec<_> = relocations.collect();
        offsets.sort_unstable();
        return ordered(source, output, width, order, offsets.into_iter());
    }
    ordered(source, output, width, order, relocations)
}

fn ordered(
    source: &[u8],
    output: &mut [u8],
    width: AddressWidth,
    order: Endian,
    relocations: impl Iterator<Item = u64>,
) -> Option<usize> {
    let word = width as usize;
    let big = order == Endian::Big;
    let address = |bytes: &[u8], at| match width {
        AddressWidth::Bits32 => order.read32(bytes, at).map(u64::from),
        AddressWidth::Bits64 => order.read64(bytes, at),
    };
    let mut relocations = relocations.peekable();
    let (mut at, mut pending) = (0, None);
    let mut last_terminator = 0;
    let maximum = if word == 4 { u64::from(u32::MAX) } else { u64::MAX };
    let mut spans = Vec::new();
    while at + 2 * word <= source.len() {
        while relocations.peek().is_some_and(|&offset| offset < at as u64) {
            relocations.next();
        }
        let low_relocated = relocations.peek().is_some_and(|&offset| offset < (at + word) as u64);
        let relocated = relocations.peek().is_some_and(|&offset| offset < (at + 2 * word) as u64);
        let low = address(source, at)?;
        let high = address(source, at + word)?;
        if (low, high) == (0, 0) && !relocated {
            pending = None;
            at += 2 * word;
            last_terminator = at;
            continue;
        }
        if low == maximum && !low_relocated {
            // Zero may be a discarded base or a valid address zero. Without
            // target ownership, do not misclassify relative rows as survivors.
            if relocated && address(output, at + word)? == 0 {
                return None;
            }
            at += 2 * word; // Base-address selections have no expression.
            continue;
        }
        let length = usize::from(order.read16(source, at + 2 * word)?);
        let end = at.checked_add(2 * word + 2)?.checked_add(length)?;
        if end > source.len() {
            return None;
        }
        let zero = address(output, at)? == 0 && address(output, at + word)? == 0;
        if zero && relocated {
            pending.get_or_insert(at);
        } else if let Some(start) = pending.take() {
            spans.push((start, at));
        }
        at = end;
    }
    if last_terminator != at || source[at..].iter().any(|&byte| byte != 0) {
        return None;
    }
    let mut repaired = 0;
    for (mut start, end) in spans {
        while start < end {
            let low = address(output, start)?;
            if low == maximum {
                start += 2 * word;
                continue;
            }
            for field in [start, start + word] {
                output[field..field + word].fill(0);
                output[field + if big { word - 1 } else { 0 }] = 1;
            }
            repaired += 1;
            start += 2 * word + 2 + usize::from(order.read16(source, start + 2 * word)?);
        }
    }
    Some(repaired)
}
