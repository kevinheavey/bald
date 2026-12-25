use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;

use crate::NAMES;

const INVALID: &str = "the replacement read-only arena is malformed";

/// The room a moved table of `size` bytes gets beyond twice that: four times
/// as much, from 16 to 64 KiB.
pub fn slack(size: u64) -> u64 {
    size.saturating_mul(4).clamp(16 << 10, 64 << 10)
}

/// The end of the room constants can use, before any allocated dynamic table.
pub(super) fn limit(state: &State) -> Result<u64, String> {
    let rodata = state.rodata;
    let end = rodata.end();
    let used = rodata.vaddr() + rodata.used();
    let mut limit = end;
    for (i, area) in state.dynamic.iter().enumerate() {
        if area.capacity() == 0 {
            continue;
        }
        let after = area.end();
        if area.vaddr() < used || after > end || area.vaddr() % 16 != 0 || area.capacity() % 16 != 0 {
            return Err(INVALID.into());
        }
        let offset = rodata.offset() + (area.vaddr() - rodata.vaddr());
        if area.offset() != offset {
            return Err(INVALID.into());
        }
        for prior in state.dynamic[..i].iter().filter(|a| a.capacity() != 0) {
            let prior_end = prior.end();
            if area.vaddr() < prior_end && prior.vaddr() < after {
                return Err(INVALID.into());
            }
        }
        limit = limit.min(area.vaddr());
    }
    Ok(limit)
}

/// Reserve missing tables atomically. An existing moved table keeps its address.
pub(super) fn reserve(state: &State, sizes: [u64; 5]) -> Result<[Area; 5], String> {
    let mut tail = limit(state)?;
    let used = state.rodata.vaddr() + state.rodata.used();
    let mut dynamic = state.dynamic;
    for (n, size) in sizes.into_iter().enumerate() {
        let area = &mut dynamic[n];
        if area.capacity() != 0 || size == 0 {
            // The version requirements keep their previous extent when unchanged.
            if n != 4 || size != 0 {
                *area = area
                    .with_used(size)
                    .ok_or_else(|| format!("the moved {} is full", String::from_utf8_lossy(NAMES[n])))?;
            }
            continue;
        }
        let capacity = size
            .checked_mul(2)
            .and_then(|n| n.checked_add(slack(size)))
            .and_then(|n| n.checked_add(15))
            .map(|n| n & !15)
            .ok_or(INVALID)?;
        let at = tail
            .checked_sub(capacity)
            .map(|at| at & !15)
            .filter(|&at| at >= used)
            .ok_or("the replacement read-only arena is full")?;
        let offset = state.rodata.offset() + (at - state.rodata.vaddr());
        *area = Area::new(at, offset, size, capacity).ok_or(INVALID)?;
        tail = at;
    }
    Ok(dynamic)
}

#[cfg(test)]
mod tests {
    use super::limit;
    use bald_elf_replace_spans::cursor::Area;
    use bald_elf_replace_state::State;

    fn reserve(state: &mut State, sizes: [u64; 5]) -> Result<(), String> {
        state.dynamic = super::reserve(state, sizes)?;
        Ok(())
    }

    fn fresh() -> State {
        State { rodata: Area::new(0x100000, 0x2000, 0x1000, 0x100000).unwrap(), ..State::default() }
    }

    #[test]
    fn unused_tables_leave_constant_room_and_file_geometry_unchanged() {
        let mut state = fresh();
        let before = state.rodata;
        reserve(&mut state, [0; 5]).unwrap();
        assert_eq!(state.rodata, before);
        assert_eq!(state.dynamic, [Area::default(); 5]);
        assert_eq!(limit(&state).unwrap(), before.vaddr() + before.capacity());
    }

    #[test]
    fn tables_take_disjoint_tail_storage_with_matching_file_offsets() {
        let mut state = fresh();
        let before = state.rodata;
        reserve(&mut state, [100, 200, 0, 64, 0]).unwrap();
        let tables: Vec<_> = state.dynamic.iter().filter(|a| a.capacity() != 0).collect();
        assert_eq!(tables.len(), 3);
        for table in &tables {
            assert!(table.vaddr() >= before.vaddr() + before.used());
            assert!(table.vaddr() + table.capacity() <= before.vaddr() + before.capacity());
            assert_eq!(table.offset() - before.offset(), table.vaddr() - before.vaddr());
        }
        for pair in tables.windows(2) {
            assert!(pair[1].vaddr() + pair[1].capacity() <= pair[0].vaddr());
        }
        assert_eq!(limit(&state).unwrap(), state.dynamic[3].vaddr());
        assert_eq!(state.rodata, before);
    }

    #[test]
    fn later_tables_preserve_existing_storage_and_room_for_constants() {
        let mut state = fresh();
        reserve(&mut state, [100, 200, 0, 0, 80]).unwrap();
        let original = state.dynamic;
        reserve(&mut state, [150, 200, 32, 0, 0]).unwrap();
        assert_eq!(state.dynamic[0], original[0].with_used(150).unwrap());
        assert_eq!(state.dynamic[1], original[1]);
        assert_eq!(state.dynamic[4], original[4]);
        assert!(state.dynamic[2].vaddr() + state.dynamic[2].capacity() <= original[1].vaddr());
        assert_eq!(limit(&state).unwrap(), state.dynamic[2].vaddr());
        let original = state.dynamic;
        let mut too_large = [0; 5];
        too_large[0] = original[0].capacity() + 1;
        assert!(reserve(&mut state, too_large).is_err());
        assert_eq!(state.dynamic, original);
    }

    #[test]
    fn allocation_cannot_overlap_constants_and_failure_is_atomic() {
        let mut state = fresh();
        state.rodata = state.rodata.with_used(state.rodata.capacity() - 16).unwrap();
        let original = state.dynamic;
        assert!(reserve(&mut state, [1, 0, 0, 0, 0]).is_err());
        assert_eq!(state.dynamic, original);
        let mut state = fresh();
        let original = state.dynamic;
        assert!(reserve(&mut state, [1, u64::MAX, 0, 0, 0]).is_err());
        assert_eq!(state.dynamic, original);
    }

    #[test]
    fn overlapping_and_mismapped_storage_are_rejected() {
        let mut state = fresh();
        reserve(&mut state, [1, 1, 0, 0, 0]).unwrap();
        state.dynamic[1] = state.dynamic[0];
        assert!(limit(&state).is_err());
        let mut state = fresh();
        reserve(&mut state, [1, 0, 0, 0, 0]).unwrap();
        let area = state.dynamic[0];
        state.dynamic[0] = Area::new(area.vaddr(), area.offset() + 1, area.used(), area.capacity()).unwrap();
        assert!(limit(&state).is_err());
    }
}
