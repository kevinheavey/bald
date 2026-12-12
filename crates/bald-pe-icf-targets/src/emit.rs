par.iter(&**nodes).with_min_len(256).filter(|node| !node.targets.is_empty()).for_each(|node| {
    let oi = node.input.object().index();
    let object = &objects[oi];
    let resolved = object.relocs(node.input.section().index()).map(|reloc| {
        // Malformed indices, which relocation resolution reports,
        // name nothing.
        let Some(symbol) = object.symbols.get(reloc.symbol.index()) else {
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
            // Match relocation resolution's object-local definition first.
            if kept[oi].get(si).copied().unwrap_or(false)
                && !(symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                    && roles[oi][si].is_some_and(|role| role.replaces_name(object.symbol_name(symbol))))
                && !object.is_droppable_section(si)
            {
                return section_target(InputSectionRef::from_indices_unchecked(oi, si), symbol.value);
            }
        } else if symbol.section_number == IMAGE_SYM_ABSOLUTE && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
            return Target::Absolute(u64::from(symbol.value));
        }
        let name = object.symbol_name(symbol);
        if let Some(&target) = definitions.get(name) {
            return target;
        }
        // A weak name may have a different absolute fallback in each
        // object, even when its external spelling is identical.
        if let Some(fallback) =
            object.weak_fallback_index(reloc.symbol).and_then(|id| object.symbols.get(id.index()))
            && fallback.section_number == IMAGE_SYM_ABSOLUTE
        {
            return Target::Absolute(u64::from(fallback.value));
        }
        Target::Name(name)
    });
    for (index, target) in resolved.enumerate() {
        // SAFETY: checked prefix sums assign one range per node; the
        // immutable relocation iterator initializes every slot exactly once.
        unsafe { writer.write(node.targets.start + index, target) };
    }
})
