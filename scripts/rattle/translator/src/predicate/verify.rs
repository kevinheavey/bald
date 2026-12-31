//! Reverse exactly the binder movement in the printed MIR. In particular
//! calls to *other* methods of the trait keep their own parameters.
use super::*;

struct Restore {
    // The receiver and the original anonymous type of each impl.
    implementations: BTreeMap<String, String>,
    defaults: BTreeMap<String, String>,
    consumers: BTreeMap<String, (String, String, String, usize)>,
}

impl Restore {
    fn new(plan: &Plan, types: &syntax::Types) -> Result<Self> {
        let mut implementations = BTreeMap::new();
        let mut defaults = BTreeMap::new();
        let mut consumers = BTreeMap::new();
        for (path, group) in plan {
            let params = &types[path];
            let bare = path.strip_prefix("::").context("missing predicate trait path")?;
            let e = &params.element;
            defaults.insert(format!("<Self as {bare}<{e}, {PARAM}>>::"), format!("<Self as {bare}<{e}>>::"));
            for (receiver, element) in &params.implementations {
                let key = format!(">::{}(_1: {receiver}, _2: &{PARAM})", group.method);
                let args = vec![format!("&{element}"); group.arity].join(", ");
                let original = format!("&impl Fn({args}) -> bool");
                ensure!(
                    implementations.insert(key, original).is_none(),
                    "ambiguous predicate implementation signatures"
                );
            }
            for (usage, sites) in &group.uses {
                let Use { receiver, element, predicate, .. } = usage;
                let before = format!("<{receiver} as {bare}<{element}>>::");
                let after = format!("<{receiver} as {bare}<{element}, {predicate}>>::");
                let call = format!("{}(", group.method);
                let method = format!("{}::<{predicate}>(", group.method);
                let entry = consumers.entry(after).or_insert((before, call, method, 0));
                entry.3 += sites.len();
            }
        }
        Ok(Self { implementations, defaults, consumers })
    }

    fn normalize(mut self, now: &str) -> Result<String> {
        let mut result = String::with_capacity(now.len());
        let mut argument: Option<String> = None;
        for line in now.split_inclusive('\n') {
            if line.starts_with("fn ") {
                argument = None;
                if line.contains(PARAM)
                    && let Some(key) = self.implementations.keys().find(|k| line.contains(k.as_str())).cloned()
                {
                    argument = self.implementations.remove(&key);
                }
            }
            if line.trim_end() == "}" {
                argument = None;
            }
            if !line.contains(PARAM) && !line.contains(" as ") {
                result.push_str(line);
                continue;
            }
            let mut fixed = line.to_string();
            if let Some(anonymous) = &argument {
                fixed = fixed.replace(&format!("&{PARAM}"), anonymous);
            }
            for (current, original) in &self.defaults {
                if fixed.contains(current) {
                    fixed = fixed.replace(current, original);
                }
            }
            for (current, (original, call, method, left)) in &mut self.consumers {
                if !fixed.contains(current) {
                    continue;
                }
                let selected = format!("{current}{call}");
                if fixed.contains(&selected) {
                    ensure!(*left > 0 && fixed.matches(&selected).count() == 1, "duplicate predicate call");
                    *left -= 1;
                    fixed = fixed.replace(&selected, &format!("{original}{method}"));
                }
                // The other methods do not take the lifted argument.
                fixed = fixed.replace(current, original);
            }
            result.push_str(&fixed);
        }
        ensure!(self.implementations.is_empty(), "missing rewritten predicate implementation");
        ensure!(self.consumers.values().all(|c| c.3 == 0), "missing concrete predicate call");
        Ok(result)
    }
}

pub(super) fn compare(old: &str, new: &str, plan: &Plan, types: &syntax::Types) -> Result<usize> {
    let normalized = Restore::new(plan, types)?.normalize(new)?;
    crate::mir_labels::compare(old, &normalized).context("moving a private predicate changed Rust MIR")
}
