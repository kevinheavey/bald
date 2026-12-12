struct SectionPlan {
    first: usize,
    out_off: u64,
    len: usize,
    /// Each CIE's canonical fragment and whether this section emits it.
    cies: Vec<(EhFrameFragmentId, bool)>,
}
/// The fragment list built in parallel: per-section counts, a serial plan
/// over CIEs only, then each section's fragments into its own slice.
fn collect_parallel<'link>(
    par: &bald_par::Par,
    sections: &[InputSectionId],
    parsed: Vec<(Vec<Rec>, Vec<CieKey<'link>>)>,
) -> Result<EhFrames> {
    struct Counts {
        fdes: usize,
        fde_bytes: u64,
        /// FDEs preceding each CIE, in record order.
        before_cies: Vec<usize>,
    }
    let counts: Vec<Counts> = (par.iter(&parsed))
        .map(|(recs, _)| {
            let mut counts = Counts { fdes: 0, fde_bytes: 0, before_cies: Vec::new() };
            for rec in recs {
                if rec.is_cie() {
                    counts.before_cies.push(counts.fdes);
                } else {
                    counts.fdes += 1;
                    counts.fde_bytes += u64::from(rec.len);
                }
            }
            counts
        })
        .collect();
    fn cie_key<'a, 'link>(keys: &'a [CieKey<'link>], rec: &Rec) -> Result<&'a CieKey<'link>> {
        keys.get(rec.payload.0 as usize).ok_or_else(|| missing("CIE record has no deduplication key"))
    }
    let chunk = parsed.len().div_ceil(rayon::current_num_threads() * 4).max(256);
    let chunk_firsts = par
        .chunks(&parsed, chunk)
        .enumerate()
        .map(|(index, part)| -> Result<FxHashMap<&CieKey<'link>, (usize, usize)>> {
            let mut firsts = FxHashMap::default();
            for (offset, (recs, keys)) in part.iter().enumerate() {
                let section = index * chunk + offset;
                for (ordinal, rec) in recs.iter().filter(|rec| rec.is_cie()).enumerate() {
                    firsts.entry(cie_key(keys, rec)?).or_insert((section, ordinal));
                }
            }
            Ok(firsts)
        })
        .collect::<Result<Vec<_>>>()?;
    let mut firsts: FxHashMap<&CieKey<'link>, (usize, usize)> = FxHashMap::default();
    for chunk_firsts in chunk_firsts {
        for (key, first) in chunk_firsts {
            firsts.entry(key).or_insert(first);
        }
    }
    let emitted: Vec<(Vec<usize>, u64)> = (par.iter(&parsed).enumerate())
        .map(|(section, (recs, keys))| -> Result<(Vec<usize>, u64)> {
            let (mut ordinals, mut bytes) = (Vec::new(), 0u64);
            for (ordinal, rec) in recs.iter().filter(|rec| rec.is_cie()).enumerate() {
                if firsts[cie_key(keys, rec)?] == (section, ordinal) {
                    ordinals.push(ordinal);
                    bytes += u64::from(rec.len);
                }
            }
            Ok((ordinals, bytes))
        })
        .collect::<Result<_>>()?;
    let mut starts = Vec::with_capacity(parsed.len());
    let (mut frag_count, mut size, mut fde_count) = (0usize, 0u64, 0usize);
    for (counts, (ordinals, bytes)) in counts.iter().zip(&emitted) {
        starts.push((frag_count, size));
        frag_count += counts.fdes + ordinals.len();
        size += counts.fde_bytes + bytes;
        fde_count += counts.fdes;
    }
    let fragment = |section: usize, ordinal: usize| -> Result<EhFrameFragmentId> {
        let (ordinals, _) = &emitted[section];
        let rank = ordinals.partition_point(|&emitted| emitted < ordinal);
        EhFrameFragmentId::try_from_usize(starts[section].0 + counts[section].before_cies[ordinal] + rank)
            .ok_or_else(|| missing("too many rebuilt .eh_frame records"))
    };
    let owners: FxHashMap<&CieKey<'link>, EhFrameFragmentId> = firsts
        .iter()
        .map(|(&key, &(section, ordinal))| Ok((key, fragment(section, ordinal)?)))
        .collect::<Result<_>>()?;
    let plans: Vec<SectionPlan> = par
        .iter(&parsed)
        .enumerate()
        .map(|(section, (recs, keys))| -> Result<SectionPlan> {
            let (ordinals, _) = &emitted[section];
            let cies = recs
                .iter()
                .filter(|rec| rec.is_cie())
                .enumerate()
                .map(|(ordinal, rec)| {
                    let emits = ordinals.binary_search(&ordinal).is_ok();
                    let idx = if emits { fragment(section, ordinal)? } else { owners[cie_key(keys, rec)?] };
                    Ok((idx, emits))
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(SectionPlan {
                first: starts[section].0,
                out_off: starts[section].1,
                len: counts[section].fdes + ordinals.len(),
                cies,
            })
        })
        .collect::<Result<_>>()?;
    with_plan!(sections, (plans, frag_count, size, fde_count), include!("emit.rs"))
}
