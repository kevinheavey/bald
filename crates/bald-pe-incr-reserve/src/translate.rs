{
    prepared.reserves = vec![(0, 0); prepared.outsecs.len()];
    let common_output = prepared.common_out.map(|id| prepared.canonical(id).index());
    for (index, outsec) in prepared.outsecs.iter_mut().enumerate() {
        // Every reservable section gets room: a new section may need it.
        // Uninitialized data reserves address space only.
        if !RESERVED.contains(&outsec.name.as_slice())
            || (outsec.size == 0
                && prepared.out_index.get(outsec.name.as_slice()).is_some_and(|id| id.index() != index))
        {
            continue;
        }
        let prefix = outsec.raw_size();
        let virtual_tail = prefix < outsec.size && (outsec.has_raw || outsec.name != b".bss");
        let alignment = outsec.align.max(1);
        let start = if virtual_tail { prefix } else { outsec.size }.next_multiple_of(alignment);
        let scale = scales.iter().find(|(name, _)| *name == outsec.name).map_or(1, |&(_, scale)| u64::from(scale));
        // Room for the largest uninitialized contribution to move with its
        // growth (`place`'s for a large section), up to 16 MiB of file.
        let uninitialized = match largest[index] {
            0 => 0,
            size => (size + (size / 16).max(4096)).min(16 << 20),
        };
        let len = (reserve_for(&outsec.name, hot[index], outsec.size, scale) + uninitialized).next_multiple_of(4096);
        prepared.reserves[index] = (start, len);
        if virtual_tail {
            let shift = tail_shift(prefix, start + len, alignment);
            outsec.size += shift;
            outsec.initialized_size = Some(start + len);
            par.iter_mut(&mut prepared.placements).for_each(|placements| {
                for placement in placements {
                    if !placement.dropped() && placement.out.index() == index {
                        shift_offset(&mut placement.off, prefix, shift);
                    }
                }
            });
            if common_output == Some(index) {
                for offset in prepared.common_place.values_mut() {
                    shift_offset(offset, prefix, shift);
                }
                for (offset, _) in &mut prepared.common_spans {
                    shift_offset(offset, prefix, shift);
                }
            }
            for merged in prepared.merged.iter_mut().flatten() {
                if merged.target.index() == index {
                    shift_offset(&mut merged.offset, prefix, shift);
                }
            }
        } else {
            outsec.size = start + len;
            if outsec.has_raw {
                outsec.initialized_size = None;
            }
        }
    }
}
