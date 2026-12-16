{
    let mut frag_start = Vec::with_capacity(merge_inputs.len() + 1);
    let mut at = 0usize;
    for group in &groups {
        for &count in &group.counts {
            frag_start.push(at);
            at += count as usize;
        }
    }
    frag_start.push(at);
    Grouped { groups, frag_start }
}
