//! A consumer can pass an ordinary concrete Clone type to a generic
//! override. The companion impl must be defined by that type's owner.
//! Discover the substitution before emitting dependencies.
use super::*;

fn requested(plan: &Plan, facts: &str) -> Result<BTreeSet<String>> {
    let Some(family) = plan.families.get("Clone") else { return Ok(BTreeSet::new()) };
    let mut out = BTreeSet::new();
    for line in facts.lines().filter_map(|l| l.strip_prefix("forward_nominal\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [selected, param, concrete] = fields.as_slice() else { bail!("invalid nominal dispatch argument") };
        if (*selected == "-" || family.implementations.contains_key(*selected)) && family.parameters.contains(*param) {
            out.insert(concrete.to_string());
        }
    }
    Ok(out)
}

fn consumer(p: &Package, id: &str, r: &Resolver<'_>) -> Result<BTreeSet<String>> {
    // This is only a way to avoid compiling unrelated units twice.
    // Macro-only calls that elude discovery must still type check and
    // pass the concrete dispatch inventory during ordinary generation.
    let mut files = Vec::new();
    crate::specialize::files(&p.src, &mut files)?;
    let mut found = false;
    for path in files {
        if fs::read_to_string(path)?.contains("clone_from") {
            found = true;
            break;
        }
    }
    if !found {
        return Ok(BTreeSet::new());
    }
    let regular = r.forward(id, p, &p.src, false)?;
    if !regular.lines().any(|l| l.starts_with("forward_impl\t") && l.contains("\tClone\tclone_from\t")) {
        return Ok(BTreeSet::new());
    }
    let (tests, _) = crate::test_scope::TestScope::inspect(id, p, r, || r.forward(id, p, &p.src, true))?;
    let facts = format!("{regular}\n--tests--\n{}", tests.unwrap_or_default());
    let mut plan = Plan::default();
    plan.declare(&p.src, &facts)?;
    plan.uses(&p.src, &facts)?;
    requested(&plan, &facts)
}

pub(crate) fn demands(graph: &crate::graph::Graph, order: &[String], r: &Resolver<'_>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for name in order {
        let p = &graph[name];
        if p.deps.is_empty() || !p.blockers.is_empty() {
            continue;
        }
        // This lookahead cannot approve a translation. A failing unit
        // may still work after earlier transformations or be blocked by
        // a dependency. Its ordinary compiler checks remain mandatory.
        match consumer(p, &ident(name), r) {
            Ok(needed) => out.extend(needed),
            Err(e) => eprintln!(
                "{name}: could not precompute Clone requirements: {}",
                e.to_string().lines().next().unwrap_or_default()
            ),
        }
    }
    out
}

fn definitions(facts: &str) -> impl Iterator<Item = (&str, &str)> {
    facts.lines().filter_map(|s| s.strip_prefix("forward_default_clone\t")?.split_once('\t'))
}

pub(super) fn candidate(facts: &str, r: &Resolver<'_>) -> bool {
    definitions(facts).any(|(ty, _)| r.default_clones.contains(ty))
}

pub(super) fn supply(plan: &mut Plan, src: &Path, facts: &str, r: &Resolver<'_>) -> Result<()> {
    let (ordinary, tests) = facts.split_once("\n--tests--\n").unwrap_or((facts, ""));
    let fallback = requested(plan, facts)?;
    let verified = definitions(tests).map(|(_, site)| site).collect::<BTreeSet<_>>();
    for (ty, at) in definitions(ordinary) {
        if !r.default_clones.contains(ty) && !fallback.contains(ty) {
            continue;
        }
        ensure!(verified.contains(at), "default Clone implementation is not verified in test mode");
        let (file, pos) = site(src, at)?;
        ensure!(
            plan.files.entry(file).or_default().default_clones.insert(pos),
            "ambiguous default Clone implementation"
        );
    }
    Ok(())
}
