use super::{graph::Graph, model::Model};
use serde_json::{Value, json};

pub fn coverage(g: &Graph, m: &Model, mode: &str) -> Value {
    let ds = &g.dsos;
    let o = &g.occurrences;
    let at = &m.retained_at;
    let has = |index| at.contains_key(&index);
    let why = &m.retention_reasons;
    let pos = g.regular_position;
    let def = g.definition_target.zip(g.definition_position);
    let ct = g.common_target;
    let nt = g.naked_target;
    let named = g.mentions(m.loaded.iter().copied(), nt);
    let primary = has(g.duplicate_naked_target);
    let alternate = has(g.duplicate_naked_provider);
    json!({
        format!("mode_{mode}"):true,
        "as_needed":o.iter().any(|x|x.as_needed),
        "no_as_needed":o.iter().any(|x|!x.as_needed),
        "weak_program_reference":!g.weak_roots.is_empty(),
        "weak_dso_reference":ds.iter().any(|d|d.edges.iter().any(|e|e.weak)),
        "strong_dso_reference":ds.iter().any(|d|d.edges.iter().any(|e|!e.weak)),
        "transitive_retention":why.values().any(|&v|v=="dso"),
        "dropped":m.retained.len()!=ds.len(),
        "retained_only_by_no_as_needed":why.iter().any(|(i,&v)|v=="unconditional"&&!g.strong_roots.contains(i)),
        "weak_program_provider_dropped":g.weak_roots.iter().any(|i|!has(*i)),
        "weak_dso_provider_dropped":ds.iter().any(|d|has(d.index)&&d.edges.iter().any(|e|e.weak&&!m.loaded.contains(&e.target))),
        "input_needed_edge":ds.iter().any(|d|!d.needed.is_empty()),
        "referenced_input_needed_edge":ds.iter().any(|d|d.edges.iter().any(|e|d.needed.contains(&e.target))),
        "unreferenced_input_needed_edge":ds.iter().any(|d|d.needed.iter().any(|i|!d.edges.iter().any(|e|e.target==*i))),
        "backward_input_needed_edge":ds.iter().any(|d|d.needed.iter().any(|&i|i<d.index)),
        "forward_input_needed_edge":ds.iter().any(|d|d.needed.iter().any(|&i|i>d.index)),
        "weak_input_needed_edge":ds.iter().any(|d|d.edges.iter().any(|e|e.weak&&d.needed.contains(&e.target))),
        "input_needed_chain":ds.iter().any(|d|d.needed.iter().any(|&i|!ds[i].needed.is_empty())),
        "deep_provider_retained_directly":!m.deep_promotions.is_empty(),
        "indirect_dependency_activated":!m.activations.is_empty(),
        "indirect_provider_not_direct":m.loaded.iter().any(|&i|!has(i)),
        "program_promotes_indirect":g.strong_roots.iter().any(|i|has(*i)&&m.loaded.iter().any(|&j|ds[j].needed.contains(i))),
        "weak_program_resolved_indirectly":g.weak_roots.iter().any(|i|m.loaded.contains(i)&&!has(*i)),
        "repeated_input":o.len()>ds.len(),
        "mixed_mode_repeat":o.iter().any(|a|o.iter().any(|b|a.dso==b.dso&&a.as_needed!=b.as_needed)),
        "dropped_then_retained":o.iter().enumerate().any(|(p,x)|x.as_needed&&at.get(&x.dso).is_some_and(|&q|q>p)),
        "duplicate_direct_suppressed":!m.repeated_direct.is_empty(),
        "repeat_activates_dependency":m.activations.iter().any(|&i|o[..i].iter().any(|x|x.dso==o[i].dso)),
        "regular_after_dso":pos>0,
        "regular_after_provider_occurrence":o[..pos].iter().any(|x|g.strong_roots.contains(&x.dso)),
        "regular_after_retained_provider":g.strong_roots.iter().any(|i|at.get(i).is_some_and(|&p|p<pos)),
        "late_regular_requires_repeat":g.strong_roots.iter().any(|i|o[..pos].iter().any(|x|x.dso==*i)&&at.get(i).is_some_and(|&p|p>=pos)),
        "regular_archive":g.regular_archive,
        "orphan_strong_naked":true,
        "naked_strong_undefined":true,
        "naked_undefined_after_provider":o[..g.naked_position].iter().any(|x|x.dso==nt),
        "naked_undefined_retains_provider":at.get(&nt).is_some_and(|&p|p>=g.naked_position),
        "naked_undefined_resolved_later":def.is_some_and(|(i,p)|i==nt&&g.naked_position<p),
        "naked_dynsym_undefined":g.definition_target!=Some(nt)&&named,
        "naked_dynsym_omitted":g.definition_target!=Some(nt)&&!named,
        "naked_distinct_first_provider":primary&&!alternate,
        "naked_distinct_alternate_provider":!primary&&alternate,
        "naked_after_distinct_providers":!primary&&!alternate,
        "regular_definition":def.is_some(),
        "final_weak_definition":def.is_some()&&g.definition_weak,
        "regular_reference_before_definition":def.is_some_and(|(_,p)|pos<p),
        "regular_reference_retains_before_definition":def.is_some_and(|(i,p)|at.get(&i).is_some_and(|&q|pos<q&&q<p)),
        "weak_definition_before_strong":g.weak_definition_position.is_some(),
        "weak_definition_suppresses_provider":def.is_some_and(|(i,p)|g.weak_definition_position.is_some_and(|q|o[q..p].iter().any(|x|x.dso==i)&&!has(i))),
        "definition_before_requester":g.definition_position==Some(0),
        "definition_between_requester_and_provider":def.is_some_and(|(i,p)|p>0&&o[p..].iter().any(|x|x.dso==i)),
        "definition_after_retained_provider":def.is_some_and(|(i,p)|at.get(&i).is_some_and(|&q|q<p)),
        "definition_suppresses_provider":def.is_some_and(|(i,p)|g.definition_source_dso.and_then(|j|at.get(&j)).is_some_and(|&q|q<p)&&!has(i)),
        "common_before_provider":o[g.common_position..].iter().any(|x|x.dso==ct),
        "common_after_provider":o[..g.common_position].iter().any(|x|x.dso==ct),
        "common_retains_provider":matches!(why.get(&ct),Some(&"common"|&"mixed")),
        "common_fallback":!has(ct),
        "common_displaced_by_strong":g.common_override_position.is_some(),
        "displaced_common_retains_provider":g.common_override_position.is_some_and(|p|at.get(&ct).is_some_and(|&q|q<p)),
        "strong_closes_common_before_provider":g.common_override_position.is_some_and(|p|!has(ct)&&o[p..].iter().any(|x|x.dso==ct))
    })
}
