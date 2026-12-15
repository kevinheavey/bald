{
    let mut next = symbols.dynstr.len();
    for name in &names {
        offsets.push(DynStringOffset::from_usize_unchecked(next));
        next += name.len() + 1;
    }
    let start = symbols.dynstr.len();
    symbols.dynstr.reserve(next - start + (64 << 10));
    let base = output_base(&mut symbols.dynstr);
    const AHEAD: usize = 8;
    let mut hashes = UninitVec::<DynamicSymbolHash>::new(names.len());
    let hashes_out = hashes.writer();
    par.chunks(&names, RUN).zip(par.chunks(&offsets, RUN)).enumerate().for_each(|(run, (names, offsets))| {
        for (index, (&name, &offset)) in names.iter().zip(offsets).enumerate() {
            if let Some(ahead) = names.get(index + AHEAD) {
                prefetch_read(*ahead);
            }
            // SAFETY: prefix sums give distinct reserved ranges; runs partition hash slots.
            unsafe {
                write_name(base, offset.index(), name);
                hashes_out.write(run * RUN + index, dynamic_symbol_hashes(name, policy.hash_style).into());
            }
        }
    });
    // SAFETY: every slot was written above.
    symbols.hashes = Some(unsafe { hashes.assume_init() });
    // SAFETY: every byte of `start..next` was written above.
    unsafe { symbols.dynstr.set_len(next) };
}
