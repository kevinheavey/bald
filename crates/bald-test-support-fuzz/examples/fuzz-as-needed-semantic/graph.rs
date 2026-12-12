//! Two independent DAGs: references follow numeric order, while declared
//! dependencies follow build order. Every indirectly loaded library has a
//! complete dependency closure for its strong references.
use bald_test_support_fuzz::Rng;
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Serialize)]
pub struct Edge {
    pub target: usize,
    pub weak: bool,
}
#[derive(Serialize)]
pub struct Alias {
    pub target: usize,
    pub value: usize,
}
#[derive(Serialize)]
pub struct Dso {
    pub index: usize,
    pub soname: String,
    pub root_value: usize,
    pub probe_value: usize,
    pub edges: Vec<Edge>,
    pub needed: BTreeSet<usize>,
    pub aliases: Vec<Alias>,
}
#[derive(Clone, Copy, Serialize)]
pub struct Occurrence {
    pub dso: usize,
    pub as_needed: bool,
}

#[derive(Serialize)]
pub struct Graph {
    pub dsos: Vec<Dso>,
    pub occurrences: Vec<Occurrence>,
    pub regular_position: usize,
    pub regular_archive: bool,
    pub naked_position: usize,
    pub naked_target: usize,
    pub duplicate_naked_position: usize,
    pub duplicate_naked_target: usize,
    pub duplicate_naked_provider: usize,
    pub duplicate_naked_placement: usize,
    pub weak_definition_position: Option<usize>,
    pub definition_position: Option<usize>,
    pub definition_target: Option<usize>,
    pub definition_source_dso: Option<usize>,
    pub definition_weak: bool,
    pub common_position: usize,
    pub common_target: usize,
    pub common_override_position: Option<usize>,
    pub build_order: Vec<usize>,
    pub strong_roots: Vec<usize>,
    pub weak_roots: Vec<usize>,
}

fn sample(rng: &mut Rng, from: &[usize], min: usize, max: usize) -> Vec<usize> {
    let count = rng.int(min, max.min(from.len()));
    let mut result = rng.sample(from, count);
    result.sort_unstable();
    result
}

fn libraries(rng: &mut Rng, n: usize) -> (Vec<Dso>, Vec<usize>) {
    // One provider for COMMON outside the dependency graph, followed by
    // the primary and alternate providers of an otherwise naked symbol.
    let mut dsos: Vec<_> = (0..n + 2)
        .map(|index| {
            let later: Vec<_> = (index + 1..n - 1).collect();
            let targets = sample(rng, &later, 0, 2);
            Dso {
                index,
                soname: format!("libneed_{index}.so"),
                root_value: rng.int(3, 40),
                probe_value: rng.int(41, 90),
                edges: targets.into_iter().map(|target| Edge { target, weak: rng.chance(0.4) }).collect(),
                needed: BTreeSet::new(),
                aliases: vec![],
            }
        })
        .collect();
    let value = dsos[n].root_value;
    dsos[n + 1].aliases.push(Alias { target: n, value });
    let mut order: Vec<_> = (0..n + 2).collect();
    rng.shuffle(&mut order);
    let mut rank = vec![0; n + 2];
    let mut safe = vec![false; n + 2];
    for (i, &d) in order.iter().enumerate() {
        rank[d] = i;
        safe[d] = dsos[d].edges.iter().all(|e| e.weak || safe[e.target]);
    }
    for d in &mut dsos {
        let eligible: Vec<_> = (0..n - 1).filter(|&i| safe[i] && rank[i] < rank[d.index]).collect();
        for edge in &d.edges {
            if eligible.contains(&edge.target) && rng.chance(0.35) {
                d.needed.insert(edge.target);
            }
        }
        let extras: Vec<_> = eligible.into_iter().filter(|i| !d.needed.contains(i)).collect();
        d.needed.extend(sample(rng, &extras, 0, 2));
    }
    let mut pending: Vec<_> = dsos.iter().flat_map(|d| d.needed.iter().copied()).collect();
    let mut expanded = BTreeSet::new();
    while let Some(i) = pending.pop() {
        if expanded.insert(i) {
            let d = &mut dsos[i];
            d.needed.extend(d.edges.iter().filter(|e| !e.weak).map(|e| e.target));
            pending.extend(&d.needed);
        }
    }
    (dsos, order)
}

fn provider(occ: &[Occurrence], dso: usize) -> usize {
    occ.iter().position(|o| o.dso == dso).unwrap()
}

fn occurrences(rng: &mut Rng, dsos: &[Dso], strong: &[usize]) -> Vec<Occurrence> {
    let n = dsos.len() - 2;
    let mut order: Vec<_> =
        (0..dsos.len()).map(|dso| Occurrence { dso, as_needed: dso >= n || rng.chance(0.7) }).collect();
    let mut activation = vec![];
    for parent in dsos {
        for &bridge in &parent.needed {
            if !strong.contains(&bridge) && !dsos[bridge].needed.is_subset(&parent.needed) {
                activation.push((parent.index, bridge));
            }
        }
    }
    if !activation.is_empty() && rng.chance(0.65) {
        let (parent, bridge) = rng.choice(&activation);
        let bridge = Occurrence { dso: bridge, as_needed: true };
        order.splice(..0, [bridge, Occurrence { dso: parent, as_needed: false }, bridge]);
    }
    for _ in 0..rng.int(1, 4) {
        let dso = rng.below(n);
        // Strong imports must have at least one later provider.
        let limit = if dsos[dso].edges.iter().any(|e| !e.weak) { provider(&order, dso) } else { order.len() };
        order.insert(rng.int(0, limit), Occurrence { dso, as_needed: rng.chance(0.7) });
    }
    order
}

impl Graph {
    pub fn generate(rng: &mut Rng) -> Self {
        let n = rng.int(5, 8);
        let (dsos, build_order) = libraries(rng, n);
        let strong_roots = sample(rng, &(0..n).collect::<Vec<_>>(), 1, 3);
        let mut weak_roots = sample(rng, &(0..n).filter(|i| !strong_roots.contains(i)).collect::<Vec<_>>(), 0, 3);
        let mut occurrences = occurrences(rng, &dsos, &strong_roots);
        let mut requests = vec![];
        for d in &dsos {
            for e in &d.edges {
                if !e.weak && !d.needed.contains(&e.target) {
                    requests.push((d.index, e.target));
                }
            }
        }
        let mut definition_target = None;
        let mut definition_source_dso = None;
        let mut definition_position = None;
        let mut definition_weak = false;
        let mut weak_definition_position = None;
        if !requests.is_empty() && rng.chance(0.85) {
            let (dso, target) = rng.choice(&requests);
            definition_source_dso = Some(dso);
            definition_target = Some(target);
            occurrences.insert(0, Occurrence { dso, as_needed: false });
            let first = provider(&occurrences, target);
            let pos = match rng.below(3) {
                0 => 0,
                1 => rng.int(1, first),
                _ => rng.int(first + 1, occurrences.len()),
            };
            definition_position = Some(pos);
            definition_weak = rng.chance(0.25);
            if !definition_weak && pos > 0 && rng.chance(0.75) {
                weak_definition_position = Some(rng.below(pos));
            }
            weak_roots.retain(|&i| i != target);
        }
        let candidates: Vec<_> = (0..n).filter(|i| dsos.iter().all(|d| !d.needed.contains(i))).collect();
        let common_target = rng.choice(&candidates);
        let common_position = rng.int(0, occurrences.len());
        let mut common_override_position = None;
        if common_position < occurrences.len()
            && rng.chance(0.75)
            && let Some(first) = (common_position..occurrences.len()).find(|&i| occurrences[i].dso == common_target)
        {
            common_override_position = Some(if first > common_position && rng.chance(0.5) {
                rng.int(common_position + 1, first)
            } else {
                rng.int(first + 1, occurrences.len())
            });
        }
        let last_provider =
            strong_roots.iter().map(|root| occurrences.iter().rposition(|o| o.dso == *root).unwrap()).min().unwrap();
        let regular_position = rng.int(0, last_provider);
        let regular_archive = rng.chance(0.5);
        let naked_target = rng.choice(&candidates);
        weak_roots.retain(|&i| i != naked_target);
        let naked_position = rng.int(0, occurrences.len());
        let duplicate_naked_placement = rng.below(3);
        let duplicate_naked_position = match duplicate_naked_placement {
            0 => provider(&occurrences, n),
            1 => provider(&occurrences, n + 1),
            _ => occurrences.len(),
        };
        Self {
            dsos,
            occurrences,
            regular_position,
            regular_archive,
            naked_position,
            naked_target,
            duplicate_naked_position,
            duplicate_naked_target: n,
            duplicate_naked_provider: n + 1,
            duplicate_naked_placement,
            weak_definition_position,
            definition_position,
            definition_target,
            definition_source_dso,
            definition_weak,
            common_position,
            common_target,
            common_override_position,
            build_order,
            strong_roots,
            weak_roots,
        }
    }

    pub fn mentions(&self, indices: impl IntoIterator<Item = usize>, target: usize) -> bool {
        indices.into_iter().any(|i| {
            let d = &self.dsos[i];
            i == target || d.edges.iter().any(|e| e.target == target) || d.aliases.iter().any(|a| a.target == target)
        })
    }
}
