/// COMDAT group deduplication: for each GRP_COMDAT signature, the first file
/// in link order owns the group; other files' members are discarded. Runs
/// after archive extraction: only live files can own a group.
pub fn dedup_comdats<'link>(
    par: &Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    lld: bool,
) -> Result<Discards> {
    // Plain-C links have no COMDAT groups; skip all three passes.
    if files.iter().all(|o| o.comdat_groups.is_empty()) {
        let masks = dedup_linkonce(par, storage, files, (0..files.len()).map(|_| None).collect(), lld);
        let mut dropped = vec![None; files.len()];
        let masks = drop_link_order_dependents(par, files, masks, &mut dropped);
        return Ok(Discards { masks, dropped_bytes: dropped });
    }

    // Sharded by name route: a signature's occurrences all land in one shard
    // and each shard walks files in command-line order, so the winner matches
    // the serial scan's.

    // Phase A (parallel per shard): first occurrence wins, later ones lose and
    // keep their content slice for the mask fill.
    let read_order = bald_resolve_load_order::group_files(files);
    let prefetch = prefetch_ahead();
    let reordered_prefetch: Option<Vec<FileRef<'link>>> =
        read_order.as_ref().filter(|_| prefetch).map(|order| order.iter().map(|&file| files[file]).collect());
    let prefetch_files = reordered_prefetch.as_deref().unwrap_or(files);
    let losers: Vec<Vec<LostGroup<'link>>> = par
        .into_iter(0..NSHARDS)
        .map(|sh| {
            // Size once from the shard's occurrence count to avoid rehashing. C++
            // links repeat each signature about three times, so half the bound still
            // avoids rehashing while faulting in half the pages. The loser list
            // reserves the full bound: untouched capacity costs no faults.
            let cap: usize = files.iter().map(|o| (o.comdat_offsets[sh + 1] - o.comdat_offsets[sh]) as usize).sum();
            let mut table: hashbrown::HashTable<(u64, u32), ArenaAlloc> =
                hashbrown::HashTable::with_capacity_in(cap / 2, ArenaAlloc::new(storage));
            let mut lost = Vec::with_capacity(cap);
            let mut ahead = prefetch.then(|| Lookahead::new(prefetch_files, sh));
            for ordinal in 0..files.len() {
                let fi = read_order.as_ref().map_or(ordinal, |order| order[ordinal]);
                let obj = files[fi];
                let file = FileId::from_usize_unchecked(fi);
                let (order, offsets) = (obj.comdat_order, obj.comdat_offsets);
                for &gi in &order[offsets[sh] as usize..offsets[sh + 1] as usize] {
                    if let Some(ahead) = &mut ahead {
                        ahead.step();
                    }
                    let g = &obj.comdat_groups[gi.index()];
                    if !g.comdat {
                        continue;
                    }
                    match table.entry(
                        g.confirm,
                        |e| same_name(e.0, e.1 as usize, g.confirm, g.sig_len as usize),
                        |e| e.0,
                    ) {
                        hashbrown::hash_table::Entry::Occupied(_) => {
                            let bytes = obj.comdat_bytes.get(gi.index()).copied().unwrap_or(COMDAT_BYTES_UNKNOWN);
                            lost.push(LostGroup { file, bytes, members: g.members });
                        }
                        hashbrown::hash_table::Entry::Vacant(v) => {
                            v.insert((g.confirm, g.sig_len));
                        }
                    }
                }
            }
            if read_order.is_some() {
                lost.sort_unstable_by_key(|group| group.file);
            }
            lost
        })
        .collect();

    // Every shard's losers are already in file order, so a file finds its own
    // by binary search. Member indices are validated for losing groups only.
    let filled = par_collect_ok(
        par,
        par.iter(files).enumerate().map(|(fi, obj)| -> Result<_> {
            let file = FileId::from_usize_unchecked(fi);
            let mut mask: Option<Vec<bool>> = None;
            let mut dropped = Some(0u64);
            for shard in &losers {
                let start = shard.partition_point(|lost| lost.file < file);
                for lost in shard[start..].iter().take_while(|lost| lost.file == file) {
                    dropped = dropped.filter(|_| lost.bytes != COMDAT_BYTES_UNKNOWN).map(|d| d + u64::from(lost.bytes));
                    let mask = mask.get_or_insert_with(|| vec![false; obj.sections.len()]);
                    for &member in lost.members {
                        let m = member.index();
                        if m >= obj.sections.len() {
                            bail!("{}: group member section index out of range", obj.name);
                        }
                        mask[m] = true;
                    }
                }
            }
            Ok((mask, dropped))
        }),
    )?;
    let (masks, mut dropped): (Vec<_>, Vec<_>) = filled.into_iter().unzip();
    // Legacy linkonce discards are rare; their files' bytes are recomputed.
    for (dropped, obj) in dropped.iter_mut().zip(files) {
        if obj.section_features.has_linkonce() {
            *dropped = None;
        }
    }
    let masks = drop_link_order_dependents(par, files, dedup_linkonce(par, storage, files, masks, lld), &mut dropped);
    Ok(Discards { masks, dropped_bytes: dropped })
}

/// Discard masks, and per file the copied bytes they drop when known
/// without re-reading headers (`None`: sum the masked headers instead).
pub struct Discards {
    pub masks: Vec<Option<Vec<bool>>>,
    pub dropped_bytes: Vec<Option<u64>>,
}

/// A link-order section outside the group it describes (GCC <= 10's
/// `__patchable_function_entries`) goes with the losing copy, as in ld.
/// Only files that lost a section pay for the header walk.
/// Sections it newly drops add their copied bytes to `dropped`.
fn drop_link_order_dependents(
    par: &Par,
    files: &[FileRef<'_>],
    mut masks: Vec<Option<Vec<bool>>>,
    dropped: &mut [Option<u64>],
) -> Vec<Option<Vec<bool>>> {
    (par.iter_mut(&mut masks).zip(par.iter_mut(dropped)).zip(par.iter(files))).for_each(|((mask, dropped), obj)| {
        let Some(mask) = mask.as_mut().filter(|_| obj.may_have_link_order) else {
            return;
        };
        // Parse listed the link-order sections; synthetic objects list none.
        let listed = obj.link_order_sections.iter().map(|&si| si as usize);
        let all = obj.link_order_sections.is_empty().then_some(0..obj.sections.len()).into_iter().flatten();
        for si in listed.chain(all) {
            let shdr = &obj.sections[si];
            if shdr.sh_flags & bald_elf_types::SHF_LINK_ORDER != 0
                && mask.get(shdr.sh_link as usize).is_some_and(|&lost| lost)
            {
                if !mask[si] && obj.sec_class.get(si).is_some_and(|class| class.copied()) {
                    *dropped = dropped.map(|d| d + shdr.sh_size);
                }
                mask[si] = true;
            }
        }
    });
    masks
}
