|index: usize| -> &[Ref] {
    member_refs[index].get_or_init(|| {
        let Some((syms, meta)) = member(index) else { return Box::default() };
        (0..syms.len())
            .filter_map(|row| {
                let m = &meta[row];
                if LazyKind::of(syms, meta, row) != Some(LazyKind::StrongUndef)
                    || m.flags & GsymMeta::REGISTER_REFERENCE != 0
                    || m.len == 0
                {
                    return None;
                }
                let name = map.find(m.h, m.c, m.len as usize)?;
                Some(Ref::new(name.entry, m.flags & GsymMeta::LOCAL_REFERENCE != 0))
            })
            .collect()
    })
}
