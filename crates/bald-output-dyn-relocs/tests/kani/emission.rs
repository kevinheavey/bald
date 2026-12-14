use super::RelrSlots;

// An arbitrary index, including the next slot after an arbitrary complete
// prefix. Check capacity, adjacency, and the last write in wider arithmetic.
#[kani::proof]
fn arbitrary_relr_slot_partitions_the_reserved_output() {
    let (offset, have, limit, count): (u64, u64, usize, usize) = kani::any();
    let size = if kani::any() { 4_usize } else { 8 };
    let plan = RelrSlots::checked(offset, have, size, count, limit);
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
    let table = RelrSlots::checked(0, length as u64, size, count, length).unwrap();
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
    let Some(table) = RelrSlots::checked(offset as u64, length as u64, size, count, limit) else {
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
    writes: usize,
    hits: u8,
    bytes: [u8; 8],
    scratch: [u8; 8],
}

// Track the whole slot containing an arbitrary file byte. Writes to
// other slots go to scratch. The byte can also be outside the section,
// including the sentinel one past the end of a zero-length file.
#[cfg(test)]
#[kani::proof]
#[kani::unwind(9)]
fn the_production_loop_writes_the_entire_reservation() {
    let (offset, length, limit, count, watch): (usize, usize, usize, usize, usize) = kani::any();
    let size = if kani::any() { 4_usize } else { 8 };
    kani::assume(watch <= limit && limit <= isize::MAX as usize);
    let Some(table) = RelrSlots::checked(offset as u64, length as u64, size, count, limit) else {
        return;
    };
    let inside = (offset..offset + length).contains(&watch);
    let owner = watch.wrapping_sub(offset) / size;
    let original: u64 = kani::any();
    let data: u64 = kani::any();
    let mask = if size == 4 { u64::from(u32::MAX) } else { u64::MAX };
    let value = if owner < count { data & mask } else { 1 };
    let expected = (original & !mask) | value;
    let file = table.write(
        WatchedWord { bytes: original.to_le_bytes(), ..WatchedWord::default() },
        |file, range| {
            assert!(range.start == offset + file.writes * size);
            assert!(range.end == range.start + size && range.end <= limit);
            file.writes += 1;
            if range.contains(&watch) {
                file.hits += 1;
                &mut file.bytes[..range.len()]
            } else {
                &mut file.scratch[..range.len()]
            }
        },
        |i| {
            assert!(i < count);
            if i == owner { data } else { kani::any() }
        },
        |file, i| {
            let written = inside && owner < i;
            file.writes == i
                && file.hits == u8::from(written)
                && u64::from_le_bytes(file.bytes) == if written { expected } else { original }
        },
    );
    assert!(file.writes == length / size);
    assert!(file.hits == u8::from(inside));
    assert!(u64::from_le_bytes(file.bytes) == if inside { expected } else { original });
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
