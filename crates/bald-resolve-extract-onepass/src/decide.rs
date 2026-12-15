#[expect(clippy::too_many_lines, reason = "one pass, read top to bottom")]
fn decide<'link, T: ExtractionInput<'link>>(
    par: &Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    (pre, on_parsed): Parse<'_, 'link>,
) -> Option<Selection> {
    let keys = storage.name_hash().keys();
    let end = files.len();
    let member = |index: usize| match files[index].extraction_view() {
        ExtractionView::Summary { syms, meta, lazy: true, .. } => Some((syms, meta)),
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
    };
    let definition = |syms: LazyRows<'_>, meta: &[GsymMeta], index: usize| {
        matches!(LazyKind::of(syms, meta, index), Some(LazyKind::Def | LazyKind::StrongDef | LazyKind::Common))
    };
    let members = (0..end).filter(|&index| member(index).is_some()).count();
    // One shard per thirty-two members, up to BUCKETS.
    let buckets = (members / 32).next_power_of_two().clamp(1, BUCKETS);
    // A shared library's reference to an archive name binds by lld's order:
    // the engine's business. Archive names hold no `@` here, so only plain
    // references can name one: those are checked as definitions are read,
    // before the map is built.
    let mut dso_refs: hashbrown::HashSet<(u64, usize)> = hashbrown::HashSet::new();
    let mut dso_bits = vec![0u64; 1 << 10];
    for file in files {
        let ExtractionView::Dso(dso) = file.extraction_view() else { continue };
        for reference in &dso.refs {
            let name = reference.name;
            if !matches!(reference.kind, bald_dynamic::DsoRefKind::Strong | bald_dynamic::DsoRefKind::Weak)
                || name.contains(&b'@')
            {
                continue;
            }
            let hash = bald_input_name::name_bytes_hash(name);
            dso_bits[(hash as usize >> 6) & 1023] |= 1 << (hash & 63);
            dso_refs.insert((bald_input_name::name_confirm(keys, name), name.len()));
        }
    }
    let referenced_by_dso = |m: &GsymMeta| {
        dso_bits[(m.h as usize >> 6) & 1023] & (1 << (m.h & 63)) != 0 && dso_refs.contains(&(m.c, m.len as usize))
    };
    let blocked = AtomicBool::new(false);
    // Whether any name has a hidden reference, and any a shared definition:
    // without both, no name can have both, and the map need not be scanned.
    let (any_local, any_shared) = (AtomicBool::new(false), AtomicBool::new(false));

    // Each group's definitions by bucket, in input order within a bucket:
    // counted first, then placed in one exactly sized array, so no list
    // grows (growing ones copied ~22 MB into fresh pages on stage-gc x16).
    let groups: Vec<GroupDefinitions> = par
        .into_iter(0..end.div_ceil(GROUP))
        .map(|group| {
            let indices = group * GROUP..((group + 1) * GROUP).min(end);
            let mut offsets = vec![0u32; buckets + 1];
            for index in indices.clone() {
                let Some((syms, meta)) = member(index) else { continue };
                for (row, m) in meta.iter().enumerate() {
                    if definition(syms, meta, row) && m.len != 0 {
                        offsets[(m.h as usize & (buckets - 1)) + 1] += 1;
                    }
                }
            }
            for bucket in 0..buckets {
                offsets[bucket + 1] += offsets[bucket];
            }
            let mut cursor = offsets.clone();
            let mut lists = vec![(0u64, 0u32, 0u32); offsets[buckets] as usize];
            for index in indices {
                let Some((syms, meta)) = member(index) else { continue };
                for (row, m) in meta.iter().enumerate() {
                    if definition(syms, meta, row) && m.len != 0 {
                        if !dso_refs.is_empty() && referenced_by_dso(m) {
                            blocked.store(true, Relaxed);
                        }
                        let at = &mut cursor[m.h as usize & (buckets - 1)];
                        lists[*at as usize] = (m.c, m.len, index as u32);
                        *at += 1;
                    }
                }
            }
            (offsets, lists)
        })
        .collect();
    if blocked.load(Relaxed) {
        return None;
    }
    let map = Map {
        buckets: par
            .into_iter(0..buckets)
            .map(|bucket| {
                let count: usize = groups.iter().map(|group| bucket_of(group, bucket).len()).sum();
                let mut table: hashbrown::HashTable<u32> = hashbrown::HashTable::with_capacity(count);
                // Room for every listed definition: entries never move
                // once the map is built (references hold their addresses).
                let mut entries: Vec<Entry> = Vec::with_capacity(count);
                let mut definers: Vec<Vec<u32>> = Vec::new();
                for group in &groups {
                    for &(confirm, len, file) in bucket_of(group, bucket) {
                        let found = table.find(confirm, |&i| {
                            let e = &entries[i as usize];
                            e.confirm == confirm && e.len == len
                        });
                        let index = match found {
                            Some(&index) => index as usize,
                            None => {
                                let next = entries.len();
                                entries.push(Entry {
                                    confirm,
                                    len,
                                    first: file,
                                    object: AtomicU32::new(NONE),
                                    shared: AtomicU32::new(NONE),
                                    local_ref: AtomicBool::new(false),
                                    definers: NONE,
                                    bucket: bucket as u8,
                                });
                                table.insert_unique(confirm, next as u32, |&i| entries[i as usize].confirm);
                                next
                            }
                        };
                        let entry = &mut entries[index];
                        if entry.first != file {
                            if entry.definers == NONE {
                                entry.definers = definers.len() as u32;
                                definers.push(vec![entry.first]);
                            }
                            let list = &mut definers[entry.definers as usize];
                            if list.last() != Some(&file) {
                                list.push(file);
                            }
                        }
                    }
                }
                Bucket { table, entries, definers }
            })
            .collect(),
    };
    drop(groups);

    // Objects' and shared libraries' definitions of archive names, and the
    // objects' references to them (the roots, made when the object is read).
    let object_roots: Vec<Vec<Reference<'_>>> = par
        .into_iter(0..end)
        .map(|index| {
            let mut found = Vec::new();
            match files[index].extraction_view() {
                ExtractionView::Object(object) => {
                    let globals = &object.symbols[object.first_global.min(object.symbols.len())..];
                    if object.versioned_globals {
                        define_default_versions(&map, keys, object, index);
                    }
                    for (symbol, m) in globals.iter().zip(object.gsym_meta_all()) {
                        if m.len == 0 {
                            continue;
                        }
                        let Some(name) = map.find(m.h, m.c, m.len as usize) else { continue };
                        if symbol.is_common() {
                            // A COMMON may be upgraded by an archive's
                            // definition: the engine's business.
                            blocked.store(true, Relaxed);
                        } else if !symbol.is_undef() {
                            name.entry.object.fetch_min(index as u32, Relaxed);
                        } else {
                            let local = symbol.st_other & 3 != 0;
                            if local {
                                name.entry.local_ref.store(true, Relaxed);
                                any_local.store(true, Relaxed);
                            }
                            if symbol.binding() != bald_elf_types::STB_WEAK {
                                found.push(Reference { name, at: name.entry.first.max(index as u32), local });
                            }
                        }
                    }
                }
                ExtractionView::Dso(dso) => {
                    for name in dso.defs.keys() {
                        let hash = bald_input_name::name_bytes_hash(name);
                        let confirm = bald_input_name::name_confirm(keys, name);
                        if let Some(found) = map.find(hash, confirm, name.len()) {
                            found.entry.shared.fetch_min(index as u32, Relaxed);
                            any_shared.store(true, Relaxed);
                        }
                    }
                }
                ExtractionView::Summary { .. } => {}
            }
            found
        })
        .collect();
    // A shared definition displaces a lazy symbol, and a hidden or
    // protected reference then leaves the name undefined without making the
    // member lazy again (LLD's Symbol::resolve): the engine's business.
    let shared_and_local = |bucket: &Bucket| {
        bucket.entries.iter().any(|entry| entry.local_ref.load(Relaxed) && entry.shared.load(Relaxed) != NONE)
    };
    if blocked.load(Relaxed)
        || any_local.load(Relaxed) && any_shared.load(Relaxed) && par.iter(&map.buckets).any(shared_and_local)
    {
        return None;
    }
    let mut roots_list: Vec<Reference<'_>> = object_roots.into_iter().flatten().collect();
    // Command-line roots (-u, the entry): forced ones at the start, the rest
    // after the last input.
    for name in roots.undefined {
        let bytes = name.as_bytes();
        let Some(found) =
            map.find(bald_input_name::name_bytes_hash(bytes), bald_input_name::name_confirm(keys, bytes), bytes.len())
        else {
            continue;
        };
        let early = roots.forced.iter().any(|forced| forced.as_bytes() == bytes);
        let referrer = if early { 0 } else { end as u32 };
        roots_list.push(Reference { name: found, at: found.entry.first.max(referrer), local: false });
    }

    include!("plan.rs")
}
