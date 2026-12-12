{
    // Tables are created in first-representative order. Aliases have
    // no fragments to deduplicate; do not revisit them in every shard.
    for (table_id, &section) in frag_table_sections.iter().enumerate() {
        let si = section.index();
        let (scan, offsets) = scanned[si];
        let own = &scan[offsets[sh] as usize..offsets[sh + 1] as usize];
        if own.is_empty() {
            continue;
        }
        let ni = sec_ni[si];
        let align = sec_align[si];
        aligns[ni.index()] = aligns[ni.index()].max(align);
        let data = merge_data[si];
        let local = &mut local[ni.index()];
        let output = writes.as_mut().map(|w| &mut w[ni.index()]);
        if long_compare {
            let results = (result_writer, result_start[table_id] + offsets[sh] as usize);
            let table = &mut long_tables[ni.index()];
            match (align == 1, hashed2) {
                (true, true) => {
                    dedup_fragment_slice_long::<false, true>(own, data, table, results, align, local, output)
                }
                (true, false) => {
                    dedup_fragment_slice_long::<false, false>(own, data, table, results, align, local, output)
                }
                (false, true) => {
                    dedup_fragment_slice_long::<true, true>(own, data, table, results, align, local, output)
                }
                (false, false) => {
                    dedup_fragment_slice_long::<true, false>(own, data, table, results, align, local, output)
                }
            }
        } else {
            let fragments = (table_writers[table_id], sh as u8);
            let table = &mut tables[ni.index()];
            if align == 1 {
                dedup_fragment_slice::<false>(own, data, table, fragments, align, local, output);
            } else {
                dedup_fragment_slice::<true>(own, data, table, fragments, align, local, output);
            }
        }
    }
}
