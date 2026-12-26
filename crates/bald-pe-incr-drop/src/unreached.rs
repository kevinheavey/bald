//! Members that only refer to each other, which no full link would load.
use rustc_hash::{FxHashMap, FxHashSet};

/// Searching further than this for what loads a member costs more than the
/// memory that an unneeded one takes.
const LIMIT: usize = 4096;

/// Once searches have met this many members, the candidates left are searched
/// in one pass: many that lead to the same long chain would each walk it.
const SEARCHED: usize = 4 * LIMIT;

/// Those of the members `candidates` that nothing but members like them leads
/// to, and what leads to them. `users`: which objects refer to a name, `None`
/// for a root, or if that is not known. `names`: what a member defines.
pub(crate) fn unreached(
    candidates: impl IntoIterator<Item = u32>,
    member: impl Fn(u32) -> bool,
    names: impl Fn(u32) -> Vec<u128>,
    users: impl Fn(u128) -> Option<Vec<u32>>,
) -> FxHashSet<u32> {
    let mut unreached = FxHashSet::default();
    let mut candidates = candidates.into_iter();
    let mut searched = 0;
    while searched <= SEARCHED {
        let Some(candidate) = candidates.next() else { return unreached };
        if unreached.contains(&candidate) {
            continue;
        }
        let mut seen = FxHashSet::from_iter([candidate]);
        let mut queue = vec![candidate];
        let mut loaded = false;
        while let Some(at) = queue.pop().filter(|_| !loaded) {
            for name in names(at) {
                let Some(users) = users(name).filter(|users| users.iter().all(|&user| member(user))) else {
                    loaded = true;
                    break;
                };
                queue.extend(users.into_iter().filter(|&user| seen.insert(user)));
            }
            loaded |= seen.len() > LIMIT;
        }
        searched += seen.len();
        if !loaded {
            unreached.extend(seen);
        }
    }
    unreached_at_once(candidates.collect(), member, names, users, unreached)
}

/// As `unreached`, which found those `known`, with no limit, for work that
/// grows with the members all candidates lead to.
fn unreached_at_once(
    candidates: Vec<u32>,
    member: impl Fn(u32) -> bool,
    names: impl Fn(u32) -> Vec<u128>,
    users: impl Fn(u128) -> Option<Vec<u32>>,
    known: FxHashSet<u32>,
) -> FxHashSet<u32> {
    let mut unreached = known;
    // Each member's users; none if one of them is no member.
    let mut found: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut used_by: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut outside = Vec::new();
    let mut queue = candidates.clone();
    while let Some(at) = queue.pop() {
        if unreached.contains(&at) || found.contains_key(&at) {
            continue;
        }
        let all: Option<Vec<Vec<u32>>> = names(at).into_iter().map(&users).collect();
        let all = all.map(|all| all.concat()).filter(|all| all.iter().all(|&user| member(user)));
        if all.is_none() {
            outside.push(at);
        }
        let all = all.unwrap_or_default();
        for &user in &all {
            used_by.entry(user).or_default().push(at);
        }
        queue.extend_from_slice(&all);
        found.insert(at, all);
    }
    // What a loaded member refers to is loaded.
    let mut loaded = FxHashSet::default();
    while let Some(at) = outside.pop() {
        if loaded.insert(at) {
            outside.extend(used_by.get(&at).into_iter().flatten());
        }
    }
    let mut queue = candidates;
    while let Some(at) = queue.pop() {
        if !loaded.contains(&at) && unreached.insert(at) {
            queue.extend(found.get(&at).into_iter().flatten());
        }
    }
    unreached
}

#[cfg(test)]
mod tests {
    use super::{SEARCHED, unreached, unreached_at_once};

    /// Object `n` defines the name `n`; `edges` are (user, name).
    fn of(candidates: &[u32], edges: &[(u32, u128)], roots: &[u128]) -> Vec<u32> {
        let users = |name: u128| {
            let users = edges.iter().filter(|edge| edge.1 == name).map(|edge| edge.0).collect();
            (!roots.contains(&name)).then_some(users)
        };
        let member = |object: u32| object != 0;
        let mut found: Vec<u32> =
            unreached(candidates.iter().copied(), member, |object| vec![u128::from(object)], users)
                .into_iter()
                .collect();
        found.sort_unstable();
        found
    }

    #[test]
    fn members_that_only_refer_to_each_other_are_not_loaded() {
        // Two cycles that share the member 2.
        let cycles = [(1, 2), (2, 1), (2, 3), (3, 2)];
        assert_eq!(of(&[1], &cycles, &[]), [1, 2, 3]);
        assert_eq!(of(&[3, 1], &cycles, &[]), [1, 2, 3]);
        assert!(of(&[], &cycles, &[]).is_empty());
        // The object 0 is no member, and a root needs no user.
        assert!(of(&[1], &[&cycles[..], &[(0, 3)]].concat(), &[]).is_empty());
        assert!(of(&[1], &cycles, &[3]).is_empty());
        // What a cycle leads to does not keep the cycle.
        assert_eq!(of(&[1, 4], &[&cycles[..], &[(3, 4), (0, 4)]].concat(), &[]), [1, 2, 3]);
    }

    #[test]
    fn one_pass_finds_what_a_search_from_each_member_does() {
        let mut state = 1u32;
        let mut random = |below: u32| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) % below
        };
        for _ in 0..2000 {
            let count = 2 + random(9);
            // Object 0, no member, is a rare user.
            let edges: Vec<(u32, u128)> = (0..random(2 * count))
                .map(|_| (if random(8) == 0 { 0 } else { 1 + random(count) }, u128::from(1 + random(count))))
                .collect();
            let roots: Vec<u128> = (0..random(2)).map(|_| u128::from(1 + random(count))).collect();
            let candidates: Vec<u32> = (0..random(count)).map(|_| 1 + random(count)).collect();
            let users = |name: u128| {
                let users = edges.iter().filter(|edge| edge.1 == name).map(|edge| edge.0).collect();
                (!roots.contains(&name)).then_some(users)
            };
            let names = |object| vec![u128::from(object)];
            // Some may be known already.
            let (first, rest) = candidates.split_at(random(candidates.len() as u32 + 1) as usize);
            let known = of(first, &edges, &roots).into_iter().collect();
            let found = unreached_at_once(rest.to_vec(), |object| object != 0, names, users, known);
            let mut found: Vec<u32> = found.into_iter().collect();
            found.sort_unstable();
            assert_eq!(found, of(&candidates, &edges, &roots), "{candidates:?} {edges:?} {roots:?}");
        }
    }

    /// Each of many members leads to the start of one long chain.
    #[test]
    fn many_members_that_lead_to_one_chain_do_not_each_walk_it() {
        let (chain, many) = (4000u32, 50_000u32);
        for loaded in [true, false] {
            let looked = std::cell::Cell::new(0usize);
            let users = |name: u128| {
                looked.set(looked.get() + 1);
                Some(match name as u32 {
                    1 if loaded => vec![0],
                    1 => vec![],
                    at if at <= chain => vec![at - 1],
                    _ => vec![chain],
                })
            };
            let names = |object| vec![u128::from(object)];
            let found = unreached(chain + 1..=chain + many, |object| object != 0, names, users);
            assert_eq!(found.len(), if loaded { 0 } else { (chain + many) as usize });
            assert!(looked.get() <= 2 * SEARCHED + 2 * (chain + many) as usize, "{}", looked.get());
        }
    }
}
