//! Positional retention. A COMMON or program demand can outlive the
//! activation of an indirect provider that satisfies a DSO demand.
use super::graph::Graph;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Serialize)]
pub struct Model {
    pub retained: Vec<usize>,
    pub loaded: BTreeSet<usize>,
    pub link_available: BTreeSet<usize>,
    pub retention_reasons: BTreeMap<usize, &'static str>,
    pub deep_promotions: Vec<usize>,
    pub activations: Vec<usize>,
    pub retained_at: BTreeMap<usize, usize>,
    pub repeated_direct: Vec<usize>,
    pub expected_exit: i32,
}

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
enum Symbol {
    Root(usize),
    Probe(usize),
    Common(usize),
}
use Symbol::{Common, Probe, Root};
const DSO: u8 = 1;
const PROGRAM: u8 = 2;
const COMMON: u8 = 4;
#[derive(Default)]
struct Demands {
    resolved: BTreeSet<Symbol>,
    causes: BTreeMap<Symbol, u8>,
}
impl Demands {
    fn demand(&mut self, s: Symbol, by: u8) {
        if !self.resolved.contains(&s) {
            *self.causes.entry(s).or_default() |= by;
        }
    }
    fn satisfy(&mut self, s: Symbol) {
        self.resolved.insert(s);
        self.causes.remove(&s);
    }
    fn activate(&mut self, s: Symbol) {
        if let Some(c) = self.causes.get_mut(&s) {
            *c &= !DSO;
        }
    }
    fn regular_events(&mut self, g: &Graph, p: usize) {
        if p == g.regular_position {
            for &index in &g.strong_roots {
                self.demand(Probe(index), PROGRAM);
            }
            if let Some(index) = g.definition_target {
                self.demand(Root(index), PROGRAM);
            }
        }
        if p == g.naked_position {
            self.demand(Root(g.naked_target), PROGRAM);
        }
        if p == g.duplicate_naked_position {
            self.demand(Root(g.duplicate_naked_target), PROGRAM);
        }
        if let Some(i) = g.definition_target
            && (Some(p) == g.weak_definition_position || Some(p) == g.definition_position)
        {
            self.satisfy(Root(i));
        }
        if p == g.common_position {
            let name = Common(g.common_target);
            self.demand(name, COMMON);
            self.activate(name);
            self.resolved.insert(name);
        }
        if Some(p) == g.common_override_position {
            self.satisfy(Common(g.common_target));
        }
    }
}

impl Model {
    pub fn predict(g: &Graph) -> Self {
        let mut m = Self::default();
        let mut demands = Demands::default();
        for (p, o) in g.occurrences.iter().enumerate() {
            demands.regular_events(g, p);
            let i = o.dso;
            let d = &g.dsos[i];
            let definitions =
                [Root(i), Probe(i), Common(i)].into_iter().chain(d.aliases.iter().map(|a| Root(a.target)));
            let hit = definitions.clone().fold(0, |bits, name| bits | demands.causes.get(&name).copied().unwrap_or(0));
            if o.as_needed && hit == 0 {
                // A repeat of an immediately available DSO can activate
                // another dependency level without being retained itself.
                if m.link_available.contains(&i) {
                    let n = m.link_available.len();
                    m.link_available.extend(&d.needed);
                    if m.link_available.len() != n {
                        m.activations.push(p);
                    }
                    for &k in &m.link_available {
                        demands.activate(Root(k));
                    }
                }
                continue;
            }
            if m.retained_at.contains_key(&i) {
                m.repeated_direct.push(p);
                continue;
            }
            if hit != 0 && m.loaded.contains(&i) && !m.link_available.contains(&i) {
                m.deep_promotions.push(i);
            }
            m.retained.push(i);
            m.retained_at.insert(i, p);
            let why = if !o.as_needed {
                "unconditional"
            } else {
                match hit {
                    DSO => "dso",
                    PROGRAM => "program",
                    COMMON => "common",
                    _ => "mixed",
                }
            };
            m.retention_reasons.insert(i, why);
            let mut pending = vec![i];
            while let Some(j) = pending.pop() {
                if m.loaded.insert(j) {
                    pending.extend(&g.dsos[j].needed);
                }
            }
            m.link_available.insert(i);
            m.link_available.extend(&d.needed);
            for name in definitions {
                demands.satisfy(name);
            }
            for &k in &m.link_available {
                demands.activate(Root(k));
            }
            for e in &d.edges {
                if !e.weak && !m.link_available.contains(&e.target) {
                    demands.demand(Root(e.target), DSO);
                }
            }
        }
        m.expected_exit = m.checksum(g);
        m
    }

    fn checksum(&self, g: &Graph) -> i32 {
        let loaded = |i| self.loaded.contains(&i) || Some(i) == g.definition_target;
        let mut total = 0;
        for &i in &g.strong_roots {
            let d = &g.dsos[i];
            let mut value = d.probe_value;
            for e in &d.edges {
                if !e.weak || loaded(e.target) {
                    value += g.dsos[e.target].root_value;
                }
            }
            total += (i % 7 + 1) * value;
        }
        if let Some(i) = g.definition_target {
            total += g.dsos[i].root_value;
        }
        for &i in &g.weak_roots {
            if loaded(i) {
                total += (i % 5 + 3) * g.dsos[i].root_value;
            }
        }
        (total & 255) as i32
    }
}
