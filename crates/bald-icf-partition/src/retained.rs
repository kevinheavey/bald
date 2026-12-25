//! Retain independent equivalence/dependency components across graph edits.
//! The initial exact partition is current. Equal initial signatures and the
//! ordered candidate dependencies completely determine later refinement.
use bald_relink_reuse::{Key, PlanPhase, Session};
use std::collections::BTreeMap;
fn root(parents: &mut [usize], mut node: usize) -> usize {
    while parents[node] != node {
        parents[node] = parents[parents[node]];
        node = parents[node];
    }
    node
}
pub fn refine_pe_components<D: Iterator<Item = usize>>(
    par: &bald_par::Par,
    initial: Vec<u32>,
    dependencies: impl Fn(usize) -> D + Sync,
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
    session: Option<&Session>,
) -> Vec<u32> {
    let Some(session) = session else {
        return crate::refine_classes(par, initial, dependencies, hash, equal);
    };
    // Most partitions settle in one pass. Build component keys only if
    // that pass split a class and some nodes could still split further.
    let mut initial = initial;
    if crate::refine_once(par, &mut initial, &hash, &equal).is_empty() {
        return initial;
    }
    let phase = PlanPhase::PeIcfComponents;
    let n = initial.len();
    let mut counts = vec![0usize; n];
    for &class in &initial {
        counts[class as usize] += 1;
    }
    if counts.iter().all(|&count| count <= 1) {
        return initial;
    }
    // Singleton classes cannot split. Their outgoing references cannot make
    // other partitions dependent on one another (notably a unique entry point).
    let edges: Vec<Vec<usize>> =
        (0..n).map(|i| if counts[initial[i] as usize] > 1 { dependencies(i).collect() } else { Vec::new() }).collect();
    let mut parents: Vec<_> = (0..n).collect();
    for i in 0..n {
        for j in edges[i].iter().copied().chain(std::iter::once(initial[i] as usize)) {
            let a = root(&mut parents, i);
            let b = root(&mut parents, j);
            parents[a] = b;
        }
    }
    let mut groups = BTreeMap::<usize, Vec<usize>>::new();
    for i in 0..n {
        let r = root(&mut parents, i);
        groups.entry(r).or_default().push(i);
    }
    // Components are disjoint and cover the node domain. Union-find is now
    // finished, so reuse its slots for each node's component-local index.
    for members in groups.values() {
        for (local, &node) in members.iter().enumerate() {
            parents[node] = local;
        }
    }
    let (signatures, _) =
        crate::partition(par, n, |i| hash(i, &initial), |a, b| initial[a] == initial[b] && equal(a, b, &initial));
    let mut proof_groups = Vec::new();
    let mut work = initial.clone();
    let mut reused = 0;
    let mut considered = 0;
    for members in groups.values().filter(|members| members.len() > 1) {
        considered += members.len();
        let mut key = Key::default();
        key.bytes(b"icf-component-v2");
        key.bytes(phase.name().as_bytes());
        key.word(members.len() as u64);
        for &i in members {
            key.word(parents[initial[i] as usize] as u64);
            key.word(parents[signatures[i] as usize] as u64);
            key.word(edges[i].len() as u64);
            for j in &edges[i] {
                key.word(parents[*j] as u64);
            }
        }
        let key = key.finish();
        let saved = session.probe(key).and_then(|bytes| {
            let classes = bald_cache_codec::indices::decode::<1>(&bytes)?;
            valid_classes(&classes, members, &initial).then_some((classes, bytes))
        });
        if saved.is_some() {
            reused += members.len();
            for &i in members {
                work[i] = i as u32;
            }
        }
        proof_groups.push((members, key, saved));
    }
    let mut result = crate::refine_classes(par, work, |i| edges[i].iter().copied(), hash, equal);
    for (members, key, saved) in proof_groups {
        if let Some((classes, bytes)) = saved {
            for (i, &[class]) in classes.iter().enumerate() {
                result[members[i]] = members[class] as u32;
            }
            session.record_shared(key, bytes);
        } else {
            let classes: Vec<_> = members.iter().map(|&i| [parents[result[i] as usize]]).collect();
            if let Some(bytes) = bald_cache_codec::indices::encode(&classes) {
                session.record_owned(key, bytes);
            }
        }
    }
    session.account_plans(phase, reused, considered - reused);
    result
}

fn valid_classes(classes: &[[usize; 1]], members: &[usize], initial: &[u32]) -> bool {
    classes.len() == members.len()
        && classes.iter().enumerate().all(|(i, &[class])| {
            class <= i && initial[members[i]] == initial[members[class]] && classes[class] == [class]
        })
}

#[test]
fn reject_invalid_local_representatives() {
    let valid = |classes: &[[usize; 1]]| valid_classes(classes, &[1, 2, 3, 4], &[0, 1, 1, 1, 4]);
    assert!(valid(&[[0], [0], [2], [3]]));
    assert!(!valid(&[[0]]));
    assert!(!valid(&[[0], [2], [2], [3]]));
    assert!(!valid(&[[0], [0], [1], [3]]));
    assert!(!valid(&[[0], [0], [0], [0]]));
    assert!(!valid(&[[0], [1], [2], [usize::MAX]]));
}
