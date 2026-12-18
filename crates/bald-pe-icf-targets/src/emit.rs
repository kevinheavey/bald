{
    // Prefix sums make every consecutive group of nodes own one range.
    // Split at group boundaries instead of maintaining a slice per node.
    let mut rest = targets.as_mut_slice();
    let jobs: Vec<_> = nodes
        .chunks(nodes_per_job)
        .map(|group| {
            let first = group[0].targets.start;
            let len = group.last().unwrap().targets.end - first;
            let (chunk, tail) = std::mem::take(&mut rest).split_at_mut(len);
            rest = tail;
            (group, first, chunk)
        })
        .collect();
    assert!(rest.is_empty());
    par.into_iter(jobs).for_each(|(group, first, chunk)| {
        // Remember only the previous binding, never its symbol's offset.
        // Resolve command overrides before using it and exclude local-only
        // COMDATs whose bindings depend on the symbol's name and class.
        let mut local = None::<(InputSectionRef, Option<u32>)>;
        for node in group.iter().filter(|node| !node.targets.is_empty()) {
            let oi = node.input.object().index();
            let object = &objects[oi];
            let mut resolve = |symbol_id: SymbolId| {
                // Malformed indices, which relocation resolution reports,
                // name nothing.
                let Some(symbol) = object.symbols.get(symbol_id.index()) else {
                    return Target::Name(b"");
                };
                if symbol.section_number > 0 {
                    if overrides_inputs
                        && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && let Some(target @ Target::Absolute(_)) = definitions.get(object.symbol_name(symbol))
                    {
                        return *target;
                    }
                    let si = symbol.section_number as usize - 1;
                    let input = InputSectionRef::from_indices_unchecked(oi, si);
                    if let Some((previous, id)) = local
                        && input == previous
                    {
                        return id.map_or(Target::Section(input, symbol.value), |id| Target::Candidate(id, symbol.value));
                    }
                    // The candidate builder already checked liveness and
                    // discardability for every section it gave an id.
                    if let Some(id) = ids[oi].get(si).map(|entry| entry.get())
                        && (id.is_some() || (kept[oi][si] && !object.is_droppable_section(si)))
                    {
                        if let Some(role @ (Comdat::LocalOnly { .. } | Comdat::LocalOnlyAssociative { .. })) =
                            roles[oi][si]
                        {
                            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL
                                || !role.replaces_name_with(|| object.symbol_name(symbol))
                            {
                                return section_target(input, symbol.value);
                            }
                        } else {
                            local = Some((input, id));
                            return id.map_or(Target::Section(input, symbol.value), |id| Target::Candidate(id, symbol.value));
                        }
                    }
                } else if symbol.section_number == IMAGE_SYM_ABSOLUTE
                    && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL
                {
                    return Target::Absolute(u64::from(symbol.value));
                }
                let name = object.symbol_name(symbol);
                if let Some(&target) = definitions.get(name) {
                    return target;
                }
                // A weak name may have a different absolute fallback in each
                // object, even when its external spelling is identical.
                if let Some(fallback) =
                    object.weak_fallback_index(symbol_id).and_then(|id| object.symbols.get(id.index()))
                    && fallback.section_number == IMAGE_SYM_ABSOLUTE
                {
                    return Target::Absolute(u64::from(fallback.value));
                }
                Target::Name(name)
            };
            let relocs = object.relocs(node.input.section().index());
            assert_eq!(relocs.len(), node.targets.len());
            let base = node.targets.start - first;
            let resolved = relocs.map(|reloc| resolve(reloc.symbol));
            for (slot, value) in chunk[base..][..resolved.len()].iter_mut().zip(resolved) {
                *slot = value;
            }
        }
    });
}
