//! In a stripped image, the entry PC is the first placement witness.
//! Each direct branch from known code proposes one more address. The
//! caller still checks class membership, all bytes and every field.
use crate::{Bad, Bindings, Elf, Error, Input, Unsupported, code, direct_targets, resolved};
use bald_validate_elf::Section;
use std::collections::{BTreeMap, btree_map::Entry};

pub(super) fn discover(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    bindings: &Bindings<'_>,
    text: &Section<'_>,
) -> Result<BTreeMap<Input, u64>, Error> {
    if !bindings.defines(b"_start") || image.entry == 0 {
        return Err(Unsupported("stripped folding without an entry anchor".into()));
    }
    let (file, row) = bindings.root();
    let root = objects[file].symbols[row];
    let base = image.entry.checked_sub(root.value).ok_or("entry offset exceeds address")?;
    let entry = (file, root.section);
    let mut addresses = BTreeMap::from([(entry, base)]);
    let mut queue = vec![entry];
    let mut refs = BTreeMap::<Input, Vec<_>>::new();
    for (file, object) in objects.iter().enumerate() {
        for r in &object.relas {
            if matches!(r.kind, 2 | 4) && r.addend == -4 {
                refs.entry((file, r.section)).or_default().push(r);
            }
        }
    }
    while let Some(id @ (file, idx)) = queue.pop() {
        let Some(relas) = refs.get(&id) else { continue };
        let base = addresses[&id];
        let section = objects[file]
            .sections
            .get(idx)
            .filter(|s| code(s))
            .ok_or_else(|| Unsupported("non-code stripped entry".into()))?;
        let actual = base
            .checked_sub(text.addr)
            .and_then(|at| text.data.get(at as usize..))
            .and_then(|tail| tail.get(..section.data.len()))
            .ok_or("stripped branch source out of bounds")?;
        let branches = direct_targets(base, section.data, actual);
        for r in relas {
            let Some(&address) = branches.get(&r.offset) else { continue };
            let Some((target, 0)) = resolved(objects, bindings, file, r.symbol)? else { continue };
            if !objects[target.0].sections.get(target.1).is_some_and(code) {
                continue;
            }
            match addresses.entry(target) {
                Entry::Vacant(e) => {
                    e.insert(address);
                    queue.push(target);
                }
                Entry::Occupied(e) if *e.get() != address => {
                    return Err(Bad("inconsistent stripped branch target".into()));
                }
                Entry::Occupied(_) => {}
            }
        }
    }
    Ok(addresses)
}
