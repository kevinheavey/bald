{
    for (shard, (keyed_count, unkeyed_count, _)) in numbered.iter().enumerate() {
        bases[shard] = u32::try_from(total).expect("global-symbol count exceeds u32");
        total += (keyed_count + unkeyed_count) as usize;
    }
    u32::try_from(total).expect("global-symbol count exceeds u32");
}
