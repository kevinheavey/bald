//! Archive extraction and symbol resolution model, independent of the linker.
mod source;
use bald_test_support_fuzz::Rng;
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Serialize, Clone)]
pub struct Definition {
    name: String,
    pub kind: &'static str,
    #[serde(rename = "type")]
    ty: &'static str,
    value: u32,
    pub size: usize,
    pub align: usize,
}

impl Definition {
    fn function(name: String, kind: &'static str, value: u32) -> Self {
        Self { name, kind, ty: "func", value, size: 6, align: 16 }
    }
    fn data(rng: &mut Rng, name: String, kind: &'static str, value: u32) -> Self {
        Self { name, kind, ty: "object", value, size: rng.choice(&[8, 16, 24, 32]), align: rng.choice(&[8, 16, 32]) }
    }
    fn common(rng: &mut Rng, name: String, root: bool) -> Self {
        let sizes = [8, 16, 24, 32, 48, 64];
        let aligns = [1, 2, 4, 8, 16, 32, 64];
        let size = rng.choice(&sizes[usize::from(root)..]);
        let align = rng.choice(&aligns[if root { 3 } else { 0 }..]);
        Self { name, kind: "common", ty: "object", value: 0, size, align }
    }
    fn rank(&self) -> usize {
        match self.kind {
            "weak" => 1,
            "common" => 2,
            "strong" => 3,
            _ => unreachable!(),
        }
    }
}

#[derive(Serialize)]
struct Member {
    index: usize,
    object: String,
    trigger_value: u32,
    deps: Vec<usize>,
    defs: Vec<Definition>,
    poison: bool,
}

#[derive(Serialize)]
struct Weights {
    choice: Vec<u64>,
    data: Vec<u64>,
    root: Vec<u64>,
}

#[derive(Serialize)]
pub struct Model {
    pub live_members: BTreeSet<usize>,
    pub winners: BTreeMap<String, Definition>,
    pub checksum: u64,
}

impl Model {
    fn extract(eager: &[Vec<Definition>], members: &[Member], roots: &[usize], weights: &Weights) -> Self {
        // Every choice and data reference has an eager definition. Only
        // strong triggers and COMMON upgrades can pull in archive members.
        let mut live: BTreeSet<_> = roots.iter().copied().collect();
        let winners = loop {
            let mut winners = BTreeMap::<String, Definition>::new();
            let loaded = members.iter().filter(|m| live.contains(&m.index));
            let defs = eager.iter().flatten().chain(loaded.clone().flat_map(|m| &m.defs));
            for d in defs {
                let old = winners.entry(d.name.clone()).or_insert_with(|| d.clone());
                if d.rank() > old.rank() {
                    *old = d.clone();
                } else if d.kind == "common" && old.kind == "common" {
                    old.size = old.size.max(d.size);
                    old.align = old.align.max(d.align);
                }
            }
            let mut next = live.clone();
            for m in loaded {
                next.extend(&m.deps);
            }
            for m in members {
                if m.defs.iter().any(|d| d.kind == "strong" && winners[&d.name].kind == "common") {
                    next.insert(m.index);
                }
            }
            if next == live {
                break winners;
            }
            live = next;
        };
        let mut checksum = 0u64;
        for (prefix, ws) in [("choice", &weights.choice), ("data", &weights.data)] {
            for (i, w) in ws.iter().enumerate() {
                checksum = checksum.wrapping_add(w * u64::from(winners[&format!("{prefix}_{i}")].value));
            }
        }
        for (&member, w) in roots.iter().zip(&weights.root) {
            checksum = checksum.wrapping_add(w * u64::from(members[member].trigger_value));
        }
        Self { live_members: live, winners, checksum }
    }
}

#[derive(Serialize)]
pub struct Plan {
    arch: &'static str,
    mode: &'static str,
    choice_count: usize,
    data_count: usize,
    eager: Vec<Vec<Definition>>,
    members: Vec<Member>,
    roots: Vec<usize>,
    weak_only_triggers: BTreeSet<usize>,
    pub coverage: Value,
    weights: Weights,
    pub model: Model,
    pub gc_sections: bool,
}

impl Plan {
    pub fn generate(rng: &mut Rng, arch: &'static str, mode: &'static str) -> Self {
        let indices: Vec<_> = (0..rng.int(6, 11)).collect();
        let n = rng.int(1, 2);
        let poison: BTreeSet<_> = rng.sample(&indices, n).into_iter().collect();
        let ordinary: Vec<_> = indices.iter().copied().filter(|i| !poison.contains(i)).collect();
        let n = rng.int(1, 3.min(ordinary.len()));
        let roots = rng.sample(&ordinary, n);
        let choice_count = rng.int(3, 7);
        let data_count = rng.int(3, 7);
        let eager_count = rng.int(2, 3);
        let mut eager = vec![vec![]; eager_count];
        let mut members: Vec<_> = indices
            .iter()
            .map(|&index| Member {
                index,
                object: format!("member-{index}.o"),
                trigger_value: rng.int(1000, 9000) as u32,
                deps: vec![],
                defs: vec![],
                poison: poison.contains(&index),
            })
            .collect();
        for &i in &ordinary {
            let candidates = ordinary.iter().copied().filter(|&j| i != j).collect::<Vec<_>>();
            let n = rng.int(0, 3.min(candidates.len()));
            members[i].deps = rng.sample(&candidates, n);
        }

        // One reachable and one weak-only archive override are guaranteed.
        for i in 0..choice_count {
            eager[i % eager_count].push(Definition::function(format!("choice_{i}"), "weak", rng.int(10, 900) as u32));
        }
        for (i, j) in [roots[0], *poison.first().unwrap()].into_iter().enumerate() {
            members[j].defs.push(Definition::function(format!("choice_{i}"), "strong", rng.int(1000, 9000) as u32));
        }
        for i in 0..choice_count {
            let name = format!("choice_{i}");
            let mut strong = i < 2;
            let n = rng.int(0, 4);
            for j in rng.sample(&indices, n) {
                let kind = if !strong && rng.chance(0.22) {
                    strong = true;
                    "strong"
                } else {
                    "weak"
                };
                let value = rng.int(10, 9000) as u32;
                if !members[j].defs.iter().any(|d| d.name == name) {
                    members[j].defs.push(Definition::function(name.clone(), kind, value));
                }
            }
        }

        // data_0 is upgraded by a real archive definition. The root member
        // introduces a COMMON that replaces data_1's weak definition.
        let mut baselines = vec!["common", "weak"];
        baselines.extend((2..data_count).map(|_| rng.choice(&["common", "common", "weak"])));
        for (i, &baseline) in baselines.iter().enumerate() {
            let name = format!("data_{i}");
            if baseline == "common" {
                let n = rng.int(2, eager_count);
                for j in rng.sample(&(0..eager_count).collect::<Vec<_>>(), n) {
                    eager[j].push(Definition::common(rng, name.clone(), false));
                }
            } else {
                let value = rng.int(10, 900) as u32;
                eager[i % eager_count].push(Definition::data(rng, name, "weak", value));
            }
        }
        let j = rng.choice(&ordinary);
        let value = rng.int(1000, 9000) as u32;
        members[j].defs.push(Definition::data(rng, "data_0".into(), "strong", value));
        members[roots[0]].defs.push(Definition::common(rng, "data_1".into(), true));

        for (i, &baseline) in baselines.iter().enumerate() {
            let name = format!("data_{i}");
            let mut strong = i == 0;
            let n = rng.int(0, 4);
            for j in rng.sample(&indices, n) {
                if members[j].defs.iter().any(|d| d.name == name) {
                    continue;
                }
                let mut kind = rng.choice(&["weak", "common", "common"]);
                if !strong && i != 1 && !poison.contains(&j) && rng.chance(0.20) {
                    kind = "strong";
                    strong = true;
                }
                let d = if kind == "common" {
                    Definition::common(rng, name.clone(), false)
                } else {
                    let value = rng.int(10, 9000) as u32;
                    Definition::data(rng, name.clone(), kind, value)
                };
                members[j].defs.push(d);
            }
            // GNU doesn't pull in strong definitions to satisfy an archive
            // COMMON replacing an eager weak symbol. Stay in the shared subset.
            if baseline == "weak"
                && strong
                && members.iter().flat_map(|m| &m.defs).any(|d| d.name == name && d.kind == "common")
            {
                for d in members.iter_mut().flat_map(|m| &mut m.defs) {
                    if d.name == name && d.kind == "strong" {
                        d.kind = "weak";
                    }
                }
            }
        }
        let mut odd_weights = |n| (0..n).map(|_| 3 + 2 * rng.below(49) as u64).collect();
        let weights = Weights {
            choice: odd_weights(choice_count),
            data: odd_weights(data_count),
            root: odd_weights(roots.len()),
        };
        let model = Model::extract(&eager, &members, &roots, &weights);
        let coverage =
            json!({"weak_only":!poison.is_empty(),"unselected_members":model.live_members.len()<members.len()});
        Self {
            arch,
            mode,
            choice_count,
            data_count,
            eager,
            members,
            roots,
            weak_only_triggers: poison,
            coverage,
            weights,
            model,
            gc_sections: rng.chance(0.5),
        }
    }
}
#[test]
fn upgrades_and_weak_only_triggers() {
    for seed in 0..100 {
        let plan = Plan::generate(&mut Rng::new(seed), "x86_64", "gnu");
        assert!(plan.model.live_members.is_disjoint(&plan.weak_only_triggers));
        assert_eq!(plan.model.winners["data_0"].kind, "strong");
        assert_eq!(plan.model.winners["data_1"].kind, "common");
        assert_eq!(plan.model.winners["choice_0"].kind, "strong");
        assert_eq!(plan.model.winners["choice_1"].kind, "weak");
    }
}
