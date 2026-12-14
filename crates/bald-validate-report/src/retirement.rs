//! Subdivide each checked extension at its owner boundaries. The history
//! begins at the first checked publication. A hole is "unused" only with
//! respect to that history, never an assertion about earlier disk contents.
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Extensions {
    // Match both virtual and file addresses, even across section shrinkage.
    seen: BTreeMap<(u64, u64), BTreeMap<u64, Option<bool>>>,
}

impl Extensions {
    pub fn record(&mut self, loads: &[Value], live: &[(u64, u64)]) -> Value {
        let mut rows = Vec::new();
        let mut present = BTreeSet::new();
        let live: BTreeMap<_, _> = live.iter().copied().collect();
        for load in loads {
            let Some(regions) = load["regions"].as_array() else { continue };
            for region in regions.iter().filter(|r| r["kind"] == "replacement") {
                let base = region["vaddr"].as_u64().unwrap();
                let limit = base + region["bytes"].as_u64().unwrap();
                let offset = region["file_offset"].as_u64().unwrap();
                present.insert((base, offset));
                let old = self.seen.entry((base, offset)).or_default();
                let mut cuts = BTreeSet::from([base, limit]);
                cuts.extend(old.range(base..limit).map(|(&start, _)| start));
                for (&start, &len) in live.range(base..limit) {
                    cuts.extend([start, start + len]);
                }
                // Save old occupancy beyond a temporarily shorter extent.
                let mut next = BTreeMap::new();
                let seen = |addr| old.range(..=addr).next_back().and_then(|(_, v)| *v);
                next.insert(limit, seen(limit).map(|_| false));
                for (&start, &end) in cuts.iter().zip(cuts.iter().skip(1)) {
                    let now = live.range(..=start).next_back().is_some_and(|(&a, &len)| start - a < len);
                    let prior = seen(start);
                    let kind = match (now, prior) {
                        (true, Some(false)) => "reused",
                        (true, _) => "live",
                        (false, Some(_)) => "retired",
                        (false, None) => "unused",
                    };
                    next.insert(start, (now || prior.is_some()).then_some(now));
                    rows.push(json!({"section":region["section"],"vaddr":start,"bytes":end-start,"kind":kind}));
                }
                for (_, v) in old.range_mut(limit..) {
                    *v = v.map(|_| false);
                }
                old.extend(next);
            }
        }
        for (key, old) in &mut self.seen {
            if !present.contains(key) {
                for v in old.values_mut() {
                    *v = v.map(|_| false);
                }
            }
        }
        json!(rows)
    }
}

#[cfg(test)]
mod tests {
    use super::{Extensions, json};
    #[test]
    fn shrink_then_regrow_inside_live_section() {
        let load =
            json!({"regions":[{"kind":"replacement","section":".bald.data","vaddr":128,"file_offset":256,"bytes":32}]});
        let mut old = Extensions::default();
        let mut advance = |size| {
            let value = old.record(std::slice::from_ref(&load), &[(128, size), (152, 8)]);
            let mut totals = std::collections::BTreeMap::new();
            for row in value.as_array().unwrap() {
                *totals.entry(row["kind"].as_str().unwrap().to_string()).or_insert(0) += row["bytes"].as_u64().unwrap();
            }
            assert_eq!(totals.values().sum::<u64>(), 32);
            json!(totals)
        };
        assert_eq!(advance(20), json!({"live":28,"unused":4}));
        assert_eq!(advance(4), json!({"live":12,"retired":16,"unused":4}));
        assert_eq!(advance(12), json!({"live":12,"retired":8,"reused":8,"unused":4}));
        assert_eq!(advance(12), json!({"live":20,"retired":8,"unused":4}));
    }
}
