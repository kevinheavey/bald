{
    let mut frags = FragmentBuffer::with_capacity(frag_count);
    let mut rest = &mut frags.spare_capacity_mut()[..frag_count];
    let mut slots = Vec::with_capacity(plans.len());
    for plan in &plans {
        debug_assert_eq!(plan.first, frag_count - rest.len());
        let (head, tail) = rest.split_at_mut(plan.len);
        slots.push(head);
        rest = tail;
    }
    let written = par
        .into_iter(slots)
        .zip(sections)
        .zip(&parsed)
        .zip(&plans)
        .map(|(((slot, &section), (recs, _)), plan)| -> Result<()> {
            let (mut at, mut out_off, mut seen_cies) = (0usize, plan.out_off, 0usize);
            for rec in recs {
                let kind = if rec.is_cie() {
                    let (_, emits) = plan.cies[seen_cies];
                    seen_cies += 1;
                    if !emits {
                        continue;
                    }
                    cie_fragment(rec)
                } else {
                    // Only CIEs that precede an FDE can own it.
                    let cie = plan.cies[..seen_cies]
                        .get(rec.payload.0 as usize)
                        .map(|&(idx, _)| idx)
                        .ok_or_else(|| missing_message(format!("FDE at {}: CIE not found", rec.in_off)))?;
                    FragKind::Fde { cie, pc_enc: rec.pc_enc }
                };
                slot[at].write(Frag { section, in_off: rec.in_off, len: rec.len, out_off, kind });
                at += 1;
                out_off += u64::from(rec.len);
            }
            if at != slot.len() {
                return Err(literal("rebuilt .eh_frame record count changed"));
            }
            Ok(())
        })
        .collect::<Vec<_>>();
    for result in written {
        result?;
    }
    // SAFETY: every section wrote exactly its planned slice (checked above),
    // and the slices partition the first `frag_count` elements.
    unsafe { frags.set_len(frag_count) };
    let mut eh = EhFrames { frags: std::sync::Arc::new(frags), size, fde_count, ..EhFrames::default() };
    if !eh.frags.is_empty() {
        eh.size += 4; // null terminator record
    }
    Ok(eh)
}
