use bald_coff::CoffObject;
use bald_par::Par;
use bald_pe_comdat::Comdat;
use rustc_hash::FxHashMap;

/// Preserve the first matching section even when several rows share a key.
/// Small tables and probes that fail a patch early need no index. Otherwise
/// switch after scanning the equivalent of two full passes over the rows.
pub fn first_by_key<'a, T>(rows: &'a [T], key: impl Fn(&'a T) -> &'a [u8]) -> impl FnMut(&[u8]) -> Option<usize> {
    let mut budget = rows.len().saturating_mul(2);
    let mut index = FxHashMap::default();
    move |wanted| {
        if rows.len() <= 24 {
            return rows.iter().position(|row| key(row) == wanted);
        }
        if budget != 0 {
            let found = rows.iter().position(|row| key(row) == wanted);
            budget = budget.saturating_sub(found.map_or(rows.len(), |i| i + 1));
            return found;
        }
        if index.is_empty() {
            index.reserve(rows.len());
            for (i, row) in rows.iter().enumerate() {
                index.entry(key(row)).or_insert(i);
            }
        }
        index.get(wanted).copied()
    }
}

/// Plain and discarded contributions are numbered among equal section names.
pub fn numbered(role: Option<Comdat>) -> bool {
    !matches!(role, Some(Comdat::Leader { .. } | Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }))
}
fn append_number(key: &mut Vec<u8>, prefix: &[u8], value: usize) {
    let mut buffer = itoa::Buffer::new();
    let digits = buffer.format(value).as_bytes();
    // Reserve once: appending the prefix and digits separately could grow a
    // short key twice at a decimal-width boundary.
    key.reserve(prefix.len() + digits.len());
    key.extend_from_slice(prefix);
    key.extend_from_slice(digits);
}

fn base_key(object: &CoffObject<'_>, role: Option<Comdat>, si: usize, ordinal: usize) -> Vec<u8> {
    let name = object.section_name_at(si);
    let mut key = name.to_vec();
    match role {
        Some(Comdat::Leader { key: leader, selection }) => {
            key.extend_from_slice(if selection == bald_pe_comdat::LeaderMode::NO_DUPLICATES {
                b"\0u\0"
            } else {
                b"\0c\0"
            });
            key.extend_from_slice(leader.name(object));
        }
        Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }) => {
            // One leader can own several equally named contributions. Their
            // input order distinguishes siblings, just as for plain sections.
            if ordinal != 0 {
                append_number(&mut key, b"\0#", ordinal);
            }
        }
        _ => append_number(&mut key, b"\0#", ordinal),
    }
    if !matches!(role, Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. })) {
        compact(&mut key, name);
    }
    key
}
/// A compact COMDAT key keeps its sharing kind and its own section's effects.
/// The third marker byte is 1 for initializer/TLS contributions, otherwise 0.
pub fn fixed_position(key: &[u8]) -> bool {
    if key.len() == 19 && key[0] == 0 && matches!(key[1], b'c' | b'u') {
        key[2] == 1
    } else {
        bald_pe_incr_refs::policy::fixed_position(key.split(|&b| b == 0).next().unwrap_or(key))
    }
}

pub fn shared(key: &[u8]) -> bool {
    key.len() == 19 && key[0] == 0 && key[1] == b'c' && key[2] <= 1
}

/// Whether a slot keeps a COMDAT copy its object gave up: a shared one, or,
/// for a copy of `name` that stands for another object's (`stand_ins`),
/// the gap a cold object's detail freed where it lies.
pub fn keeps_copy(key: &[u8], stand_ins: &[(u128, u32)], name: u128) -> bool {
    let stand_in = || stand_ins.binary_search_by_key(&name, |entry| entry.0).is_ok();
    shared(key) || stand_in() && key.starts_with(b"\0cold\0")
}

fn compact(key: &mut Vec<u8>, name: &[u8]) {
    for kind in *b"cu" {
        if key.windows(3).any(|w| w[0] == 0 && w[1] == kind && w[2] <= 1) {
            let hash = twox_hash::XxHash3_128::oneshot(key).to_le_bytes();
            let fixed = u8::from(bald_pe_incr_refs::policy::fixed_position(name));
            *key = [[0, kind, fixed].as_slice(), &hash].concat();
            break;
        }
    }
}

/// A section's stable name/ordinal or COMDAT/associative identity.
pub fn section_keys(par: &Par, object: &CoffObject<'_>, comdats: &[Option<Comdat>]) -> Vec<Vec<u8>> {
    key_table(par, object, comdats, |_| true)
}

/// Keys for a subset of sections and the parents their identities depend
/// on. Other rows stay empty. A long association chain is followed only
/// once, even when many children share it.
pub fn selected_keys(
    par: &Par,
    object: &CoffObject<'_>,
    comdats: &[Option<Comdat>],
    sections: impl IntoIterator<Item = usize>,
) -> Vec<Vec<u8>> {
    let mut needed = vec![false; object.sections.len()];
    for mut si in sections {
        while !needed[si] {
            needed[si] = true;
            match comdats.get(si).copied().flatten() {
                Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => si = parent.index(),
                _ => break,
            }
        }
    }
    key_table(par, object, comdats, |si| needed[si])
}

fn key_table(
    par: &Par,
    object: &CoffObject<'_>,
    comdats: &[Option<Comdat>],
    needed: impl Fn(usize) -> bool + Sync,
) -> Vec<Vec<u8>> {
    let mut ordinals: FxHashMap<&[u8], usize> = FxHashMap::default();
    let mut siblings = FxHashMap::default();
    let mut associative = false;
    let numbers: Vec<usize> = (0..object.sections.len())
        .map(|si| {
            let role = comdats.get(si).copied().flatten();
            let next = match role {
                Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => {
                    associative = true;
                    // A kept sibling needs the count of earlier siblings,
                    // including those omitted from the requested subset.
                    needed(parent.index())
                        .then(|| siblings.entry((object.section_name_at(si), parent.index())).or_insert(0))
                }
                _ if numbered(role) => Some(ordinals.entry(object.section_name_at(si)).or_default()),
                _ => None,
            };
            next.map_or(0, |next| {
                let ordinal = *next;
                *next += 1;
                ordinal
            })
        })
        .collect();
    // Tens of thousands of sections in a large object: their keys are built
    // and hashed in parallel.
    use rayon::prelude::*;
    let key = |(si, &ordinal): (usize, &usize)| {
        if !needed(si) {
            return Vec::new();
        }
        base_key(object, comdats.get(si).copied().flatten(), si, ordinal)
    };
    let mut keys: Vec<_> = if numbers.len() < 1024 {
        numbers.iter().enumerate().map(key).collect()
    } else {
        par.iter(&numbers).enumerate().map(key).collect()
    };
    if !associative {
        return keys;
    }
    // Resolve complete ancestry even when parents follow their children.
    // Compact each level before copying it: deep association trees otherwise
    // retain quadratically many bytes and forward chains lose their roots.
    let mut status: Vec<u8> = (0..keys.len())
        .map(|si| {
            if matches!(comdats.get(si), Some(Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }))) {
                0
            } else {
                2
            }
        })
        .collect();
    let mut pending = Vec::new();
    for start in 0..keys.len() {
        let mut current = start;
        while status[current] == 0 {
            status[current] = 1;
            pending.push(current);
            match comdats.get(current).copied().flatten() {
                Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => {
                    current = parent.index()
                }
                _ => break,
            }
        }
        // Selection diagnoses cyclic associations before these keys are used.
        // Keep this helper bounded for a malformed graph as well.
        if status[current] == 1 && pending.last().copied() != Some(current) {
            for &index in &pending {
                if needed(index) {
                    append_number(&mut keys[index], b"\0cycle#", index);
                }
                status[index] = 2;
            }
        }
        while let Some(index) = pending.pop() {
            if status[index] == 2 {
                continue;
            }
            if !needed(index) {
                status[index] = 2;
                continue;
            }
            if let Some(Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent })) =
                comdats.get(index)
            {
                let parent = parent.index();
                if parent == index {
                    // Preserve the bounded malformed self-association case
                    // without allocating a copy of the pre-marker key.
                    let key = &mut keys[index];
                    let end = key.len();
                    key.extend_from_slice(b"\0a\0");
                    key.extend_from_within(..end);
                } else {
                    let [key, parent_key] =
                        keys.get_disjoint_mut([index, parent]).expect("distinct section indices are in range");
                    key.extend_from_slice(b"\0a\0");
                    key.extend_from_slice(parent_key);
                }
            }
            compact(&mut keys[index], object.section_name_at(index));
            status[index] = 2;
        }
    }
    keys
}

/// Build one identity without allocating keys for unrelated contributions.
/// `ordinal` counts preceding numbered sections with this same input name.
pub fn section_key(
    par: &Par,
    object: &CoffObject<'_>,
    comdats: &[Option<Comdat>],
    si: usize,
    ordinal: usize,
) -> Vec<u8> {
    let role = comdats.get(si).copied().flatten();
    if !matches!(role, Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. })) {
        return base_key(object, role, si, ordinal);
    }
    let ordinal_of = |index: usize| {
        let role = comdats.get(index).copied().flatten();
        let name = object.section_name_at(index);
        (0..index)
            .filter(|&previous| {
                let other = comdats.get(previous).copied().flatten();
                // The role first: it rules out nearly all, for less than a name.
                let same_role = match role {
                    Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => {
                        matches!(other, Some(Comdat::Associative { parent: p } | Comdat::LocalOnlyAssociative { parent: p }) if p == parent)
                    }
                    _ => numbered(other),
                };
                same_role && object.section_name_at(previous) == name
            })
            .count()
    };
    let mut path = Vec::new();
    let mut current = si;
    loop {
        path.push(current);
        if path.len() > 64 {
            return section_keys(par, object, comdats).swap_remove(si);
        }
        match comdats.get(current).copied().flatten() {
            Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => current = parent.index(),
            _ => break,
        }
    }
    let mut parent: Option<Vec<u8>> = None;
    for index in path.into_iter().rev() {
        let role = comdats.get(index).copied().flatten();
        let ordinal = if index == si && numbered(role) {
            ordinal
        } else if numbered(role)
            || matches!(role, Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }))
        {
            ordinal_of(index)
        } else {
            0
        };
        let mut key = base_key(object, role, index, ordinal);
        if let Some(parent) = parent {
            key.extend_from_slice(b"\0a\0");
            key.extend_from_slice(&parent);
        }
        if matches!(role, Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. })) {
            compact(&mut key, object.section_name_at(index));
        }
        parent = Some(key);
    }
    parent.unwrap_or_default()
}
