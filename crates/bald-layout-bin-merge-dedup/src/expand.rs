{
    for (sh, &base) in bases.iter().enumerate() {
        let range = offsets[sh] as usize..offsets[sh + 1] as usize;
        for (fragment, &result) in scan[range.clone()].iter().zip(&results[range]) {
            slots[fragment.fi.index()].write(MergeFrag {
                in_off: fragment.in_off,
                out_off: (result & !DEDUP_OWNED) + base,
                len: fragment.len,
                owned: result & DEDUP_OWNED != 0,
                shard: sh as u8,
            });
        }
    }
}
