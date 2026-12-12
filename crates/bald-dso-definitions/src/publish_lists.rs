{
    let base: usize = runs.iter().map(|run| run.0.len()).sum();
    let total = base + runs.iter().map(|run| run.2.len()).sum::<usize>();
    let mut keys = std::vec::Vec::<&'link [u8]>::with_capacity(total);
    let mut symbols = std::vec::Vec::<u32>::with_capacity(total);
    {
        type Slots<'a, 'link> = (&'a mut [MaybeUninit<&'link [u8]>], &'a mut [MaybeUninit<u32>]);
        let (mut key_base, mut key_versioned) = keys.spare_capacity_mut()[..total].split_at_mut(base);
        let (mut symbol_base, mut symbol_versioned) = symbols.spare_capacity_mut()[..total].split_at_mut(base);
        let mut slots: Vec<(Slots<'_, 'link>, Slots<'_, 'link>)> = Vec::with_capacity(runs.len());
        for run in &runs {
            let (k, rest) = std::mem::take(&mut key_base).split_at_mut(run.0.len());
            key_base = rest;
            let (s, rest) = std::mem::take(&mut symbol_base).split_at_mut(run.0.len());
            symbol_base = rest;
            let (vk, rest) = std::mem::take(&mut key_versioned).split_at_mut(run.2.len());
            key_versioned = rest;
            let (vs, rest) = std::mem::take(&mut symbol_versioned).split_at_mut(run.2.len());
            symbol_versioned = rest;
            slots.push(((k, s), (vk, vs)));
        }
        let fill = |(run, ((k, s), (vk, vs))): (&Run<'link>, (Slots<'_, 'link>, Slots<'_, 'link>))| {
            for (slot, &key) in k.iter_mut().zip(&run.0) {
                slot.write(key);
            }
            for (slot, &symbol) in s.iter_mut().zip(&run.1) {
                slot.write(symbol);
            }
            for ((key, symbol), &(start, len, index)) in vk.iter_mut().zip(vs.iter_mut()).zip(&run.2) {
                key.write(&run.3[start..start + len]);
                symbol.write(index);
            }
        };
        if runs.len() > 1 {
            par.iter(&runs).zip(par.into_iter(slots)).for_each(fill);
        } else {
            runs.iter().zip(slots).for_each(fill);
        }
    }
    // SAFETY: the slots above partition the first `total` elements of
    // each vector, and every slot was written.
    unsafe {
        keys.set_len(total);
        symbols.set_len(total);
    }
    KeyList { keys, symbols }
}
