if long_compare {
    for &si in &frag_table_sections {
        result_start.push(result_start.last().unwrap() + scanned[si.index()].0.len());
    }
}
