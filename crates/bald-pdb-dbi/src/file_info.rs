fn file_info_header(module_count: usize) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    push16(&mut out, u16::try_from(module_count).map_err(|e| int_context(e, "PDB module count exceeds u16"))?);
    // NumSourceFiles is a legacy, saturated count of unique names. Readers
    // derive the actual offset-array length from the per-module file counts.
    push16(&mut out, 0);
    for index in 0..module_count {
        push16(&mut out, u16::try_from(index).map_err(|e| int_context(e, "PDB module index exceeds u16"))?);
    }
    Ok(out)
}

#[inline(never)]
fn build_file_info(par: &Par, modules: &[DbiModule<'_>]) -> Result<Vec<u8>> {
    let total = modules.iter().try_fold(0usize, |total, module| {
        total.checked_add(module.sources.len()).context("PDB source-file count overflows usize")
    })?;
    let mut out = file_info_header(modules.len())?;
    for module in modules {
        push16(
            &mut out,
            u16::try_from(module.sources.len())
                .map_err(|e| int_context(e, "PDB module source-file count exceeds u16"))?,
        );
    }
    let offsets_at = out.len();
    let offsets_size = total.checked_mul(4).context("PDB source-file offset table overflows usize")?;
    let offsets_end = offsets_at.checked_add(offsets_size).context("PDB source-file offset table overflows usize")?;
    out.resize(offsets_end, 0);
    // Every module's sources in order, hashed in parallel, their first
    // occurrences found in parallel too (serially, 135 ms of Chromium's).
    fn hashed(source: &String) -> (u64, &[u8]) {
        let mut hasher = rustc_hash::FxHasher::default();
        std::hash::Hash::hash(source.as_bytes(), &mut hasher);
        (std::hash::Hasher::finish(&hasher), source.as_bytes())
    }
    let candidates: Vec<(u64, &[u8])> =
        par.iter(modules).flat_map_iter(|module| module.sources.iter().map(hashed)).collect();
    append_names(par, &mut out, offsets_at, &candidates)
        .map_err(|e| int_context(e, "PDB source names exceed 4 GiB"))?;
    Ok(out)
}

#[inline(always)]
fn append_names(
    par: &Par,
    out: &mut Vec<u8>,
    offsets_at: usize,
    candidates: &[(u64, &[u8])],
) -> Result<(), std::num::TryFromIntError> {
    let first = bald_pdb_index::index::first_occurrences(par, candidates);
    // Each duplicate refers to an earlier row, so its offset is already
    // in the output table. Append unique strings directly after that table.
    let names_at = out.len();
    let mut unique = 0usize;
    for (index, &(_, source)) in candidates.iter().enumerate() {
        let owner = first[index] as usize;
        let offset = if owner == index {
            unique += 1;
            let offset = u32::try_from(out.len() - names_at)?;
            out.extend_from_slice(&bald_input_file_name::restore(source));
            out.push(0);
            offset
        } else {
            Le::get_at::<u32>(out, offsets_at + owner * 4)
        };
        Le::put_at::<u32>(out, offsets_at + index * 4, offset);
    }
    Le::put_at::<u16>(out, 2, unique.min(u16::MAX as usize) as u16);
    pad4(out);
    Ok(())
}
