{
    // Each member's strong references, resolved once.
    let member_refs: Vec<MemberRefs> = (0..end).map(|_| Once::new()).collect();
    let refs_of = include!("refs.rs");
    // A member's parse starts once it is first proposed: times only fall,
    // so a proposed member stays loaded (and should the plan be refused, the
    // engine reads the same slot).
    let archive_bytes = files.iter().fold(0usize, |total, file| {
        total.saturating_add(match file.extraction_view() {
            ExtractionView::Summary { lazy: true, data, .. } => data.len(),
            ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => 0,
        })
    });
    let started: Vec<AtomicBool> = (0..if pre.is_some() { end } else { 0 }).map(|_| AtomicBool::new(false)).collect();
    let parse_member = |par: &bald_par::Par, index: usize| {
        let (Some(parsed), ExtractionView::Summary { name, data, .. }) = (pre, files[index].extraction_view()) else {
            return;
        };
        if !bald_performance_policy::extraction::PRODUCTION.spawn_parsed_member(archive_bytes, data.len()) {
            return;
        }
        if let Some((_, meta)) = member(index) {
            parsed.remember_globals(index, meta);
        }
        let origin = (files[index].archive_name_len(), files[index].rank());
        if let Some(object) = parsed.fill(par, storage, index, name, data, origin)
            && let Some(analyze) = on_parsed
        {
            analyze(par, index, object);
        }
    };
    let parse_member = &parse_member;
    let time: Vec<AtomicU32> = (0..end).map(|_| AtomicU32::new(NONE)).collect();
    let propose = |r: Reference<'_>| -> Option<usize> {
        match unmet(&time, r) {
            Some(true) | None => {
                let provider = r.name.entry.first as usize;
                (time[provider].fetch_min(r.at, Relaxed) > r.at).then_some(provider)
            }
            Some(false) => None,
        }
    };
    let planned = par.scope(|par, scope| {
        let mut frontier: Vec<usize> = par.iter(&roots_list).filter_map(|&r| propose(r)).collect();
        while !frontier.is_empty() {
            frontier.sort_unstable();
            frontier.dedup();
            let starting: Vec<usize> = frontier
                .iter()
                .copied()
                .filter(|&index| started.get(index).is_some_and(|started| !started.swap(true, Relaxed)))
                .collect();
            // A few members per task, each fetching the next one's headers
            // while it parses.
            for chunk in starting.chunks(PARSE_RUN) {
                let chunk = chunk.to_vec();
                scope.spawn(move |par, _| {
                    for (k, &index) in chunk.iter().enumerate() {
                        if let Some(&next) = chunk.get(k + 1) {
                            prefetch_headers(files[next].extraction_view());
                        }
                        parse_member(par, index);
                    }
                });
            }
            frontier = par
                .iter(&frontier)
                .flat_map_iter(|&index| {
                    let at = time[index].load(Relaxed);
                    let mut next = Vec::new();
                    for (name, local) in refs_of(index).iter().map(|r| r.get(&map)) {
                        next.extend(propose(Reference { name, at: name.entry.first.max(at), local }));
                    }
                    next
                })
                .collect();
        }

        // Fixpoint: every loaded member's time is its earliest valid reference,
        // and no valid reference leaves its provider unloaded.
        let best: Vec<AtomicU32> = (0..end).map(|_| AtomicU32::new(NONE)).collect();
        let consistent = AtomicBool::new(true);
        let ties = Mutex::new(Vec::new());
        let check = |r: Reference<'_>| match unmet(&time, r) {
            // A member's hidden reference to a name a shared library defines
            // (see above).
            _ if r.local && r.name.entry.shared.load(Relaxed) != NONE => consistent.store(false, Relaxed),
            Some(true) => {
                let provider = r.name.entry.first as usize;
                if time[provider].load(Relaxed) == NONE {
                    consistent.store(false, Relaxed);
                }
                best[provider].fetch_min(r.at, Relaxed);
            }
            Some(false) => {}
            None => ties.with(|ties| ties.push((r.name.entry.first as usize, r.at))),
        };
        par.iter(&roots_list).for_each(|&r| check(r));
        let loaded: Vec<usize> = par.into_iter(0..end).filter(|&index| time[index].load(Relaxed) != NONE).collect();
        par.iter(&loaded).for_each(|&index| {
            let at = time[index].load(Relaxed);
            for (name, local) in refs_of(index).iter().map(|r| r.get(&map)) {
                check(Reference { name, at: name.entry.first.max(at), local });
            }
        });
        let fixed = par.iter(&loaded).all(|&index| best[index].load(Relaxed) == time[index].load(Relaxed));
        let decided = ties.into_inner().iter().all(|&(provider, at)| {
            let loaded = time[provider].load(Relaxed);
            loaded < at || (loaded == at && best[provider].load(Relaxed) == at)
        });
        (consistent.load(Relaxed) && fixed && decided).then_some(loaded)
    });
    let loaded = planned?;

    // The selection, as the engine reports an order-free plan's.
    let mut order = bald_resolve_scan_order::ScanOrder::new(files);
    order.choose_as_lld();
    let mut live = bald_resolve_extract_types::eager_inputs(files);
    let mut by_time: Vec<(u32, usize)> = loaded.iter().map(|&index| (time[index].load(Relaxed), index)).collect();
    par.sort_unstable(&mut by_time);
    let mut load_at = Vec::new();
    for &(at, index) in &by_time {
        live[index] = true;
        let at = at as usize;
        let read = if at < end { order.archive_start(at) } else { at };
        if read > order.archive_start(index) {
            load_at.push((index, read));
        }
    }
    Some(Selection {
        live,
        order: by_time.into_iter().map(|(_, index)| index).collect(),
        load_order: None,
        load_at,
        script_undefined: None,
        script_provided: None,
        script_definitions: Vec::new(),
    })
}
