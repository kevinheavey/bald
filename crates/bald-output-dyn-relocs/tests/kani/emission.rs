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
