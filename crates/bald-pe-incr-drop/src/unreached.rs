//! Members that only refer to each other, which no full link would load.
use rustc_hash::FxHashSet;

/// Searching further than this for what loads a member costs more than the
/// memory that an unneeded one takes.
const LIMIT: usize = 4096;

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
    for candidate in candidates {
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
        if !loaded {
            unreached.extend(seen);
        }
    }
    unreached
}

#[cfg(test)]
mod tests {
    use super::unreached;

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
}
