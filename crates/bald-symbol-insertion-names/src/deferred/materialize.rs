{
    // Count each source's names, then let each write its own slice of
    // one array in parallel, in source order.
    let sources = std::mem::take(&mut self.deferred);
    let counts: Vec<usize> = par
        .iter(&sources)
        .with_max_len(1)
        .map_par(|par, source| source_len(par, storage, source, &dso_names))
        .collect();
    let total: usize = counts.iter().sum();
    let start = self.names.len();
    self.names.reserve(total);
    let mut rest = &mut self.names.spare_capacity_mut()[..total];
    let mut slots = Vec::with_capacity(counts.len());
    for &count in &counts {
        let (head, tail) = std::mem::take(&mut rest).split_at_mut(count);
        slots.push(head);
        rest = tail;
    }
    let rows: Vec<usize> = (par.into_iter(sources).zip(slots))
        .with_max_len(1)
        .map_par(|par, (source, slot)| fill(par, storage, source, &dso_names, slot))
        .collect();
    // SAFETY: the slots partition the `total` spare elements, and `fill`
    // checked that it wrote every element of its slot.
    unsafe { self.names.set_len(start + total) };
    let mut at = start;
    for (count, rows) in counts.into_iter().zip(rows) {
        push_names(&mut self.parts, at..at + count, rows);
        at += count;
    }
    self.parts.sort_by_key(|part| match part {
        Part::Object(position, _) => *position,
        Part::Names(range, _) => self.names[range.start].0,
    });
}
