{
    let mut next = symbols.dynstr.len();
    offsets.extend(names.iter().map(|name| {
        let offset = DynStringOffset::from_usize_unchecked(next);
        next += name.len() + 1;
        offset
    }));
    let start = symbols.dynstr.len();
    symbols.dynstr.reserve(next - start + (64 << 10));
    let mut bytes = &mut symbols.dynstr.spare_capacity_mut()[..next - start];
    let mut hashes = Hashes::with_capacity(names.len());
    let slots = &mut hashes.spare_capacity_mut()[..names.len()];
    // Split at run boundaries only. Within a run the names are contiguous,
    // so each worker can advance its own slice without rereading offsets.
    let mut runs = Vec::with_capacity(names.len().div_ceil(RUN));
    for (run, (chunk, slots)) in names.chunks(RUN).zip(slots.chunks_mut(RUN)).enumerate() {
        let end = offsets.get((run + 1) * RUN).map_or(next, |offset| offset.index());
        let (out, rest) = bytes.split_at_mut(end - offsets[run * RUN].index());
        runs.push((chunk, slots, out));
        bytes = rest;
    }
    assert!(bytes.is_empty());
    const AHEAD: usize = 8;
    par.iter_mut(&mut runs).for_each(|(names, slots, out)| {
        let mut out = &mut **out;
        for (index, (&name, slot)) in names.iter().zip(slots.iter_mut()).enumerate() {
            if let Some(ahead) = names.get(index + AHEAD) {
                prefetch_read(*ahead);
            }
            out = write_name(out, name);
            slot.write(dynamic_symbol_hashes(name, policy.hash_style).into());
        }
        assert!(out.is_empty());
    });
    // SAFETY: equal-length name and hash chunks were filled together, and
    // every run consumed its whole byte slice including the NUL terminators.
    unsafe {
        hashes.set_len(names.len());
        symbols.dynstr.set_len(next);
    }
    symbols.hashes = Some(hashes);
}
