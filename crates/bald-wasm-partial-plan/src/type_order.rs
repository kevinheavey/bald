use bald_wasm_object::numbering::Partial;

/// The partial writer uses the final writer's registration rule too: code's
/// type relocations first, then imports and defined function/tag signatures.
pub fn reorder(
    opts: &bald_wasm_options::Options,
    active: &[bool],
    refs: &[(usize, usize)],
    numbering: &mut Partial<'_, '_>,
) {
    let objects = numbering.view().objects();
    let maps = numbering.view().rows();
    if numbering.groups().len() < 2
        || objects.iter().zip(active).any(|(object, &active)| active && object.modern_types())
    {
        return;
    }
    let mut order = Vec::with_capacity(numbering.groups().len());
    let mut new = vec![u32::MAX; numbering.groups().len()];
    let add = |new: &mut [u32], order: &mut Vec<u32>, ty: u32| {
        if new[ty as usize] == u32::MAX {
            new[ty as usize] = order.len() as u32;
            order.push(ty);
        }
    };
    for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        object.type_relocs(|code, ty| {
            if !object.code[code].discarded {
                add(&mut new, &mut order, maps[oi][ty as usize]);
            }
        });
    }
    for (oi, object) in objects.iter().enumerate().filter(|(oi, object)| active[*oi] && object.custom_type_relocs) {
        for custom in object.custom.iter().filter(|custom| !custom.chunk.discarded && opts.keep_custom(&custom.name)) {
            object.relocs(&custom.chunk).each_of_kind::<6>(|ty| add(&mut new, &mut order, maps[oi][ty as usize]));
        }
    }
    for &(oi, si) in refs {
        let object = &objects[oi];
        let symbol = &object.symbols[si];
        if !symbol.undefined() {
            continue;
        }
        let ty = match symbol.kind {
            0 => object.imports[symbol.index as usize].ty,
            4 => object.tag_imports[symbol.index as usize].ty,
            _ => continue,
        };
        add(&mut new, &mut order, maps[oi][ty as usize]);
    }
    for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        for (code, &ty) in object.functions.iter().enumerate() {
            if !object.code[code].discarded {
                add(&mut new, &mut order, maps[oi][ty as usize]);
            }
        }
    }
    for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        for (tag, &ty) in object.tags.iter().enumerate() {
            if !object.discarded_tags[tag] {
                add(&mut new, &mut order, maps[oi][ty as usize]);
            }
        }
    }
    // Preserve otherwise retained input type identities for partial metadata;
    // relocation-bearing users above have already established the prefix.
    for ty in 0..new.len() {
        add(&mut new, &mut order, ty as u32);
    }
    if order.iter().enumerate().all(|(index, &ty)| ty == index as u32) {
        return;
    }
    numbering.reorder(&order, &new);
}
