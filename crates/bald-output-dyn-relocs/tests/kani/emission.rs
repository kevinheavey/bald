use super::RelrSlots;

// An arbitrary index, including the next slot after an arbitrary complete
// prefix. Check capacity, adjacency, and the last write in wider arithmetic.
#[kani::proof]
fn arbitrary_relr_slot_partitions_the_reserved_output() {
    let (offset, have, limit, count): (u64, u64, usize, usize) = kani::any();
    let size = if kani::any() { 4_usize } else { 8 };
    let plan = RelrSlots::checked(bald_address_domains::FileOffset::new(offset), have, size, count, limit);
    let end = u128::from(offset) + u128::from(have);
    let needed = count as u128 * size as u128;
    let aligned = have & (size as u64 - 1) == 0;
    let fits = aligned && end <= limit as u128 && needed <= u128::from(have);
    assert!(plan.is_some() == fits);
    kani::cover!(end > u128::from(u64::MAX) && count == 1, "end wraps");
    kani::cover!(needed == u128::from(have) + size as u128 && end <= limit as u128, "one word short");
    kani::cover!(!aligned && needed < u128::from(have) && end <= limit as u128, "partial filler refused");
    if let Some(table) = plan {
        assert!(table.count == count && table.size == size);
        assert!(table.slots as u64 == have / size as u64);
        let index: usize = kani::any();
        if index < table.slots {
            let slot = table.range(index);
            let expected = u128::from(offset) + index as u128 * size as u128;
            assert!(slot.start as u128 == expected);
            assert!(slot.end as u128 == expected + size as u128);
            assert!(slot.end <= limit && slot.end as u128 <= end);
            if index > 0 {
                assert!(table.range(index - 1).end == slot.start);
            }
            if index + 1 == table.slots {
                assert!(slot.end as u128 == end);
                kani::cover!(index > 65535 && slot.end == limit && count == index, "last filler reaches file end");
            }
            kani::cover!(index == 0 && offset != 0 && count == 0, "first slot of an empty table");
        }
    }
}

// Each invocation sees exactly the slice established above. Read a full
// entry by shifts, including the BE case under swap_words' per-word contract.
// Neither file length nor table length is the unwind bound.
#[kani::proof]
#[kani::unwind(9)]
fn arbitrary_relr_slot_recovers_the_current_word_or_padding() {
    let (elf32, big): (bool, bool) = kani::any();
    let size = if elf32 { 4 } else { 8 };
    let (count, slots, index): (usize, usize, usize) = kani::any();
    kani::assume(count <= slots && slots <= isize::MAX as usize / size && index < slots);
    let length = slots * size;
    let table =
        RelrSlots::checked(bald_address_domains::FileOffset::new(0), length as u64, size, count, length).unwrap();
    let value = if elf32 { u64::from(kani::any::<u32>()) } else { kani::any() };
    let before: [u8; 10] = kani::any();
    let mut bytes = before;
    let slot = &mut bytes[1..1 + size];
    table.emit(slot, index, |requested| {
        assert!(requested == index && requested < count);
        value
    });
    if big {
        slot.reverse();
    }
    let mut decoded = 0_u64;
    for (i, &byte) in slot.iter().enumerate() {
        let shift = if big { size - 1 - i } else { i };
        decoded |= u64::from(byte) << (8 * shift);
    }
    assert!(decoded == if index < count { value } else { 1 });
    let probe: usize = kani::any();
    if probe < bytes.len() && !(1..1 + size).contains(&probe) {
        assert!(bytes[probe] == before[probe]);
    }
    kani::cover!(index > 65535 && index < count && decoded == u64::MAX && big, "high ELF64 bitmap");
    kani::cover!(index + 1 == count && decoded == 0x80000001 && elf32 && !big, "ELF32 payload end");
    kani::cover!(count == 0 && index > 65535 && decoded == 1 && elf32 && big, "empty ELF32 padding");
    kani::cover!(index + 1 == slots && index > count && decoded == 1 && !elf32 && !big, "later ELF64 filler");
}

// Observe one arbitrary byte of the file throughout the canonical LE
// write. The byte belongs either to a unique slot or to the untouched
// complement. Use the absolute file position for the specification,
// independently of RelrSlots::range.
#[kani::proof]
#[kani::unwind(9)]
fn the_writer_sets_each_reserved_byte_exactly_once() {
    let size = if kani::any() { 4_usize } else { 8 };
    let (offset, length, limit, count): (usize, usize, usize, usize) = kani::any();
    let (i, watch): (usize, usize) = kani::any();
    kani::assume(watch < limit && limit <= isize::MAX as usize);
    let Some(table) =
        RelrSlots::checked(bald_address_domains::FileOffset::new(offset as u64), length as u64, size, count, limit)
    else {
        return;
    };
    kani::assume(i <= table.slots);
    let inside = (offset..offset + length).contains(&watch);
    let relative = watch.wrapping_sub(offset);
    let owner = relative / size;
    let original: u8 = kani::any();
    let payload: u64 = kani::any();
    let word = if owner < count { payload } else { 1 };
    let expected = (word >> (8 * (relative % size))) as u8;
    let written = inside && owner < i;
    let mut stores = u8::from(written);
    let mut byte = if written { expected } else { original };
    if i == 0 {
        assert!(stores == 0 && byte == original);
    }

    let mut remaining = i..table.slots;
    if let Some(index) = remaining.next() {
        let range = table.range(index);
        let mut slot = [0u8; 8];
        table.emit(&mut slot[..range.len()], index, |read| {
            assert!(read == i && read < count);
            if read == owner { payload } else { kani::any() }
        });
        if range.contains(&watch) {
            stores += 1;
            byte = slot[watch - range.start];
        }
        assert!(remaining.start == i + 1);
        let expected_stores = u8::from(inside && owner < remaining.start);
        assert!(stores == expected_stores);
        assert!(byte == if expected_stores == 1 { expected } else { original });
        kani::cover!(i > 65535 && !written && stores == 1 && byte != original && i < count, "late change");
        kani::cover!(inside && owner == i && count == 0 && byte == 1, "first byte of an empty-table pad");
        kani::cover!(written && i >= count && byte != original, "earlier change survives padding");
    } else {
        assert!(i == table.slots && stores == u8::from(inside));
        assert!(byte == if inside { expected } else { original });
        kani::cover!(i > 0 && watch == offset + length, "first byte past the table");
    }
}

#[cfg(test)]
#[derive(Default)]
struct WatchedWord {
    offset: usize,
    size: usize,
    limit: usize,
    watch: usize,
    writes: usize,
    hits: u8,
    bytes: [u8; 8],
    scratch: [u8; 8],
}

#[cfg(test)]
impl super::RelrTarget for WatchedWord {
    fn slot(&mut self, range: std::ops::Range<usize>) -> &mut [u8] {
        assert!(range.start == self.offset + self.writes * self.size);
        assert!(range.end == range.start + self.size && range.end <= self.limit);
        // Identify the whole target as writable for Kani's loop contract.
        *self = Self { writes: self.writes + 1, ..*self };
        if range.contains(&self.watch) {
            self.hits += 1;
            &mut self.bytes[..range.len()]
        } else {
            &mut self.scratch[..range.len()]
        }
    }
}

// Track the whole slot containing an arbitrary file byte. Writes to
// other slots go to scratch. The byte can also be outside the section,
// including the sentinel one past the end of a zero-length file.
#[cfg(test)]
fn written(table: &RelrSlots, limit: usize, watch: usize, data: u64) -> (WatchedWord, u64) {
    let (offset, count, size) = (table.offset, table.count, table.size);
    let length = table.slots * size;
    let inside = (offset..offset + length).contains(&watch);
    let owner = watch.wrapping_sub(offset) / size;
    let original: u64 = kani::any();
    let mask = if size == 4 { u64::from(u32::MAX) } else { u64::MAX };
    let value = if owner < count { data & mask } else { 1 };
    let expected = (original & !mask) | value;
    let mut file = WatchedWord { offset, size, limit, watch, bytes: original.to_le_bytes(), ..WatchedWord::default() };
    table.write(
        &mut file,
        |i| {
            assert!(i < count);
            if i == owner { data } else { kani::any() }
        },
        |file, i| {
            let written = inside && owner < i;
            file.offset == offset
                && file.size == size
                && file.limit == limit
                && file.watch == watch
                && file.writes == i
                && file.hits == u8::from(written)
                && u64::from_le_bytes(file.bytes) == if written { expected } else { original }
        },
    );
    assert!(file.hits == u8::from(inside));
    assert!(u64::from_le_bytes(file.bytes) == if inside { expected } else { original });
    (file, value)
}

#[cfg(test)]
#[kani::proof]
#[kani::unwind(9)]
#[kani::solver(minisat)]
fn the_production_loop_writes_the_entire_reservation() {
    let (offset, length, limit, count, watch): (usize, usize, usize, usize, usize) = kani::any();
    let size = if kani::any() { 4_usize } else { 8 };
    kani::assume(watch <= limit && limit <= isize::MAX as usize);
    let Some(table) =
        RelrSlots::checked(bald_address_domains::FileOffset::new(offset as u64), length as u64, size, count, limit)
    else {
        return;
    };
    let inside = (offset..offset + length).contains(&watch);
    let owner = watch.wrapping_sub(offset) / size;
    let data: u64 = kani::any();
    let (file, value) = written(&table, limit, watch, data);
    assert!(file.writes == length / size);
    kani::cover!(limit == 0 && file.writes == 0, "empty file");
    kani::cover!(file.writes > count && watch == offset + length && file.hits == 0, "first byte past padding");
    if inside {
        // The stream and publication proofs use the isolated slot. Its
        // bytes must agree regardless of the rest of the reservation.
        let isolated = super::emit_observed(size, owner, (owner < count).then_some(data));
        assert!(isolated[..size] == file.bytes[..size]);
        let big: bool = kani::any();
        let mut wire = file.bytes;
        if big {
            bald_elf_byteorder::flip_observed(&mut wire, size as u64);
        }
        assert!(bald_elf_byteorder::read(&wire, 0, size, big) == Some(value));
        kani::cover!(owner > 65535 && owner + 1 == count && !big && value == u64::MAX, "late ELF64 payload");
        kani::cover!(file.writes > 65535 && count == 0 && big && size == 4 && value == 1, "empty ELF32 padding");
    }
}

// Compare the next loader operation with the requested word at the same
// position in the input. The prefix may contain repeated visits and a
// checked-read failure. A direct word can reset the mathematical cursor
// after overflow, but cannot revive a failed incremental decode.
#[cfg(test)]
#[kani::proof]
#[kani::unwind(9)]
#[kani::solver(minisat)]
fn the_written_reservation_preserves_loader_effects() {
    let (count, slots, i): (usize, usize, usize) = kani::any();
    let size = if kani::any() { 4_usize } else { 8 };
    kani::assume(count <= slots && slots <= isize::MAX as usize / size && i < slots);
    let limit = slots * size;
    let table = RelrSlots::checked(bald_address_domains::FileOffset::new(0), limit as u64, size, count, limit).unwrap();
    let (data, query, addend, bias): (u64, u64, u64, u64) = kani::any();
    let big: bool = kani::any();
    let mask = if size == 4 { u64::from(u32::MAX) } else { u64::MAX };
    kani::assume(query <= mask && addend <= mask && data <= mask);
    let (file, _) = written(&table, limit, i * size, data);
    assert!(file.writes == table.slots && file.hits == 1);

    // The prefix ends just before the selected word. At or beyond
    // count, anchor is the cursor at the end of the payload. Recover
    // the entire padding prefix in closed form, including a cursor
    // beyond the address space.
    let width = size as u128;
    let span = if size == 4 { 124_u128 } else { 504 };
    let payload = i.min(count);
    let pads = i - payload;
    let (anchor, visits, failed): (u128, usize, bool) = kani::any();
    let max = u128::from(u64::MAX);
    // Even a maximum length Rust slice made entirely of bitmaps
    // advances by less than 2^72 bytes.
    kani::assume(anchor < (1 << 72) && visits <= payload);
    kani::assume(payload != 0 || (anchor == 0 && !failed));
    let padded = |n: usize| if size == 4 { (n as u128) * 124 } else { (n as u128) * 504 };
    let before = anchor + padded(pads);

    // Specification on unencoded words, independent of file contents.
    let requested = if i < count { data } else { 1 };
    let literal = requested & 1 == 0;
    let origin = if literal { u128::from(requested) } else { before };
    let bits = if literal { 1 } else { requested >> 1 };
    let end = origin + if literal { width } else { span };
    let distance = u128::from(query).wrapping_sub(origin);
    let slot = if size == 4 { distance / 4 } else { distance / 8 };
    let expected = distance & (width - 1) == 0 && slot < 64 && (bits >> slot) & 1 == 1;

    // Read the tag and the selected bit directly from their wire bytes.
    // A literal uses the target-order integer reader.
    let mut wire = file.bytes;
    if big {
        bald_elf_byteorder::flip_observed(&mut wire, size as u64);
    }
    let octet = |j: usize| wire[if big { size - 1 - j } else { j }];
    let (mut hit, after) = if octet(0) & 1 == 0 {
        let address = bald_elf_byteorder::read(&wire, 0, size, big).unwrap();
        (address == query, u128::from(address) + width)
    } else {
        let delta = u128::from(query).wrapping_sub(before);
        let marked = if delta < span && delta & (width - 1) == 0 {
            let bit = (delta as usize >> if size == 4 { 2 } else { 3 }) + 1;
            octet(bit / 8) & (1 << (bit % 8)) != 0
        } else {
            false
        };
        (marked, before + span)
    };
    assert!(hit == expected && after == end);

    // Check the exact success boundary of the real ELF64 incremental
    // reader and iterator. A padded empty payload has no starting cursor.
    if size == 8 && !big {
        kani::assume(failed || anchor <= max);
        let rejected = failed || (pads != 0 && (count == 0 || before > max));
        let mut refused = rejected;
        if !rejected {
            let prior = (i != 0).then_some(before as u64);
            let decoded = bald_elf_replace_relr::observation::read(prior, wire, query);
            refused = decoded.is_none();
            if let Some((base, flags, next, found)) = decoded {
                assert!(u128::from(base) == origin && flags == bits && u128::from(next) == end);
                assert!(found == expected);
                hit = found;
            }
        }
        assert!(refused == (rejected || (!literal && i == 0) || end > max));
        if i >= count {
            let suffix_end = before + 504;
            assert!(refused == (failed || count == 0 || suffix_end > max));
            kani::cover!(!rejected && pads > 65535 && refused, "first overflow deep in padding");
            kani::cover!(i == 0 && refused, "padding before any literal");
        }
        kani::cover!(i > 65535 && !literal && !refused && hit, "late incremental bitmap hit");
        kani::cover!(literal && failed && after <= max && refused, "failure survives cursor reset");
    }

    let actual_visits = visits + usize::from(hit);
    let actual_value = if hit { addend.wrapping_add(bias) & mask } else { addend };
    let adjusted = u128::from(addend) + if expected { u128::from(bias) } else { 0 };
    assert!(actual_visits == visits + usize::from(expected));
    assert!(actual_value == adjusted as u64 & mask);
    if i >= count {
        assert!(actual_visits == visits && actual_value == addend);
        assert!(after == anchor + padded(pads) + span);
    }
    kani::cover!(big && size == 4 && hit && slot == 30 && adjusted > u128::from(mask), "top ELF32 bit and wrap");
    kani::cover!(big && size == 8 && hit && slot == 62 && adjusted > max, "top ELF64 bit and wrap");
    kani::cover!(!big && size == 4 && literal && visits != 0 && hit, "another literal visit");
    kani::cover!(big && count != 0 && pads > 65535 && visits > 0 && after > max, "long pads preserve visits");
}
