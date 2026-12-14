//! Single-member code COMDATs survive -r with their signatures. First
//! occurrence wins. Later copies can contribute undefined names only.
use crate::Error;
use bald_validate_elf::Elf;
use std::collections::{BTreeMap, BTreeSet};

type Groups<'a> = BTreeMap<&'a [u8], usize>;

fn members<'a>(elf: &Elf<'a>) -> Result<Groups<'a>, String> {
    let signatures = bald_validate_groups::signatures(elf).map_err(|e| e.to_string())?;
    let mut result = BTreeMap::new();
    for header in elf.sections.iter().filter(|s| s.kind == 17) {
        // signatures() checked the header, member indices and SHF_GROUP.
        let key = elf.symbols[header.info];
        if header.size != 8
            || header.name != b".group"
            || header.addr != 0
            || !matches!(key.bind, 1 | 2)
            || key.kind != 2
            || signatures.get(key.section) != Some(&Some(key.name))
            || result.insert(key.name, key.section).is_some()
        {
            return Err("expected one code member defining its COMDAT signature".into());
        }
    }
    Ok(result)
}

pub(super) fn check(objects: &[Elf<'_>], out: &Elf<'_>) -> Result<Vec<BTreeSet<usize>>, Error> {
    let mut expected = BTreeMap::new();
    let mut discarded = Vec::new();
    for obj in objects {
        let mut dead = BTreeSet::new();
        for (key, index) in members(obj).map_err(Error::Unsupported)? {
            if let std::collections::btree_map::Entry::Vacant(slot) = expected.entry(key) {
                slot.insert(obj.sections[index].name);
            } else {
                dead.insert(index);
            }
        }
        discarded.push(dead);
    }
    let actual = members(out)
        .map_err(Error::Contradiction)?
        .into_iter()
        .map(|(key, index)| (key, out.sections[index].name))
        .collect::<BTreeMap<_, _>>();
    if expected != actual {
        return Err(Error::Contradiction("wrong surviving partial COMDAT groups".into()));
    }
    Ok(discarded)
}
