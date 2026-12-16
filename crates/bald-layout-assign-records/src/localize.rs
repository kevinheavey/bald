{
    let globals = &resolution.globals;
    // Only the original spelling can supply a key to the global memo.
    enum Spelling<'a> {
        Indexed(usize),
        Rewritten(&'a [u8]),
    }
    impl<'a> Spelling<'a> {
        #[inline]
        fn for_record(globals: &[bald_resolve_types::Global<'_>], index: usize, name: &'a [u8]) -> Self {
            if std::ptr::eq(name, globals[index].name()) { Self::Indexed(index) } else { Self::Rewritten(name) }
        }
    }
    // Parse classified each defined global by its name; a definition in an
    // object without versioned names is spelled exactly as its global.
    let classify = |index: usize, name: &[u8]| match bald_version_codes::class(
        cached_classes_current,
        files,
        resolution,
        index,
        name,
    ) {
        Some(class) => {
            debug_assert_eq!(class, script.classify_global::<false>(globals, index));
            class
        }
        // LLD can strip @@VERSION from a .symtab record. That spelling
        // has its own classification, independent of the global's memo.
        None => match Spelling::for_record(globals, index, name) {
            Spelling::Indexed(index) => script.classify_global::<false>(globals, index),
            Spelling::Rewritten(name) => script.classify(name),
        },
    };
    let localize = |index: usize, symbol: &mut Sym, name: &[u8]| {
        // Compaction already makes every hidden or internal record local
        // when `hidden_local` holds, so classifying its name is wasted.
        if hidden_local && matches!(symbol.st_other & 3, 1 | 2) {
            return;
        }
        if !symbol.is_undef()
            && !resolution
                .inherited_version_nodes
                .as_ref()
                .is_some_and(|nodes| nodes.nodes.binary_search(&GlobalId::from_usize_unchecked(index)).is_ok())
            && !matches!(globals[index].def, Definition::Absolute { version_name: true, .. })
            && classify(index, name).is_none()
        {
            symbol.st_info = (STB_LOCAL << 4) | (symbol.st_info & 0xf);
        }
    };
    match records {
        GlobalRecords::General(records) => (par.iter_mut(records).enumerate()).for_each(|(index, record)| {
            if let Some(record) = record {
                localize(index, &mut record.symbol, record.name);
            }
        }),
        GlobalRecords::Fast(records) => (par.iter_mut(records).enumerate()).for_each(|(index, record)| {
            if let Some(record) = record {
                localize(index, &mut record.symbol, record.name);
            }
        }),
    }
}
