{
    let mut keys: Output<u32> = Output::with_capacity(total);
    let mut entries: Output<Entry> = Output::with_capacity(total);
    {
        let (mut key_rest, mut entry_rest) =
            (&mut keys.spare_capacity_mut()[..total], &mut entries.spare_capacity_mut()[..total]);
        let mut slots = Vec::with_capacity(parts.len());
        for part in parts {
            let (key_head, key_tail) = std::mem::take(&mut key_rest).split_at_mut(part.len());
            let (entry_head, entry_tail) = std::mem::take(&mut entry_rest).split_at_mut(part.len());
            slots.push((part, key_head, entry_head));
            (key_rest, entry_rest) = (key_tail, entry_tail);
        }
        let fill = |(part, keys, entries): (
            &Part<'a>,
            &mut [MaybeUninit<u32>],
            &mut [MaybeUninit<Entry>],
        )| {
            match part {
                Part::Names(range, rows) => {
                    let ids = member_ids(*rows);
                    for ((key, entry), &(position, name, kind, meta)) in
                        keys.iter_mut().zip(entries).zip(&names[range.clone()])
                    {
                        key.write(named((*rows, ids), name, meta));
                        entry.write((position, kind, false));
                    }
                }
                Part::Object(position, file) => {
                    let symbols = &file.symbols[file.first_global..];
                    let meta = (file.gsym_meta.len() == symbols.len()).then_some(file.gsym_meta);
                    let ids = direct.get(&(file.gsym_meta.as_ptr() as usize)).map(|&fi| &*resolution.file_globals[fi]);
                    for (at, ((key, entry), symbol)) in keys.iter_mut().zip(entries).zip(symbols).enumerate() {
                        let meta = meta.map(|meta| &meta[at]);
                        // A measured length is the name's: parse found its end.
                        let id = object_key(file, symbol, at, meta, ids);
                        key.write(id);
                        entry.write((*position, kind(symbol.is_undef(), symbol.binding() == 2), true));
                    }
                }
            }
        };
        if rayon::current_num_threads() == 1 {
            slots.into_iter().for_each(fill);
        } else {
            par.into_iter(slots).with_min_len(4).for_each(fill);
        }
    }
    // SAFETY: the parts partition both vectors' first `total` elements, and
    // each part wrote every element of its slices.
    unsafe {
        keys.set_len(total);
        entries.set_len(total);
    }
    (keys, entries)
}
