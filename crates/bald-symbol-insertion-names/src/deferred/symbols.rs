{
    let mut names = Vec::with_capacity(symbols.len());
    for (index, symbol) in symbols.iter().enumerate() {
        let (name, undefined, weak) = match symbol {
            LazySym::Def(name) => (*name, false, true),
            LazySym::StrongDef(name) | LazySym::Common(name) => (*name, false, false),
            LazySym::StrongUndef(name) => (*name, true, false),
            LazySym::WeakUndef(name) => (*name, true, true),
        };
        if lazy && undefined {
            continue;
        }
        let meta = (metadata.len() == symbols.len()).then(|| &metadata[index]);
        names.push((position, name, if lazy { Insertion::Lazy } else { kind(undefined, weak) }, meta));
    }
    Some((names, if metadata.len() == symbols.len() { metadata.as_ptr() as usize } else { 0 }))
}
