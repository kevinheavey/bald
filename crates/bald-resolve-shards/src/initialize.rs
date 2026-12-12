{
    let local = match occ.keyed() {
        false => occ.local(),
        true => {
            // SAFETY: in bounds and this shard's alone, as below.
            let index = (unsafe { slots.as_mut_ptr().add(idx).read() } & !KEYED) as usize - 1;
            let word = index / bald_resolve_lazy_table::KEY_WORD;
            let below = (1u64 << (index % bald_resolve_lazy_table::KEY_WORD)) - 1;
            word_bases[word] + (word_bits[word] & below).count_ones() - base
        }
    };
    // SAFETY: in bounds (parse validated the symbol index) and
    // disjoint: this (file, symbol)'s name belongs to this shard alone.
    unsafe { slots.write(idx, base + local) };
    let gidx = ShardGlobalId::from_u32(local);
    let (word, bit) = (gidx.index() / 64, 1u64 << (gidx.index() % 64));
    assert!(gidx.index() < region_len);
    if ready[word] & bit == 0 {
        ready[word] |= bit;
        let (name, _) = name_of(file_idx, obj, occ);
        // SAFETY: in the region (checked above), and not yet
        // initialized (its bit was clear).
        unsafe { region_ptr.add(gidx.index()).write(Global::undefined(name)) };
        initialized += 1;
    }
    // SAFETY: initialized (its bit is set), and this walk alone
    // reaches the region.
    let g = unsafe { &mut *region_ptr.add(gidx.index()) };
    (gidx, g)
}
