for (si, &representative) in representatives.iter().enumerate() {
    let table = if representative.index() == si {
        let table = FragTableId(frag_table_sections.len() as u32);
        frag_table_sections.push(MergeInputId::from_usize_unchecked(si));
        table
    } else {
        frag_table_of[representative.index()]
    };
    frag_table_of.push(table);
}
