{
    let mut frag_start = Vec::with_capacity(merge_inputs.len() + 1);
    let mut group_start = Vec::with_capacity(groups.len());
    let mut at = 0usize;
    for group in &groups {
        group_start.push(at);
        for &count in &group.counts {
            frag_start.push(at);
            at += count as usize;
        }
    }
    frag_start.push(at);
    let mut meta = UninitVec::<u32>::new(at);
    let writer = meta.writer();
    par.iter(&groups).zip(&group_start).for_each(|(group, &start)| {
        for (index, &word) in group.meta.iter().enumerate() {
            // SAFETY: groups own disjoint, consecutive fragment ranges.
            unsafe { writer.write(start + index, word) };
        }
    });
    // SAFETY: the groups' ranges cover every fragment index exactly once.
    let meta = unsafe { meta.assume_init() };
    Ok(Some(Grouped { groups, frag_start, meta }))
}
