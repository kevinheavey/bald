use bald_script_early::{Defined, FactKind, SortedFacts, input_provided, name_provided, with_dso_definitions};
use bald_script_expr::AssignId;

fn assignment_facts(provided: &[u8], active: bool) -> (AssignId, SortedFacts) {
    let id = AssignId::from_u32(7);
    let fact =
        |kind, name: &[u8], value| Defined { kind, boundary: 4, assignment: Some(id), name: name.to_vec(), value };
    (id, SortedFacts::new(vec![fact(FactKind::Defined, b"chosen", false), fact(FactKind::Provide, provided, active)]))
}

#[test]
fn dso_definition_completion_does_not_activate_a_provide_observation() {
    let (assignment, facts) = assignment_facts(b"other", false);
    let completed = with_dso_definitions(Some(&facts), &[(b"chosen".to_vec(), 1)]).unwrap();
    assert!(completed[0].value);
    assert!(!completed[1].value);
    assert!(!input_provided(Some(&completed), assignment));
    assert!(!name_provided(Some(&completed), b"chosen"));
    let (_, activated) = assignment_facts(b"other", true);
    assert!(input_provided(Some(&activated), assignment));
    assert!(name_provided(Some(&activated), b"other"));
    assert!(!input_provided(Some(&activated), AssignId::from_u32(8)));
    assert!(!name_provided(Some(&activated), b"missing"));
    assert!(with_dso_definitions(Some(&activated), &[(b"chosen".to_vec(), 1)]).unwrap()[0].value);
}

#[test]
fn displaced_dso_definition_does_not_complete_a_self_default() {
    for active in [false, true] {
        let (assignment, facts) = assignment_facts(b"chosen", active);
        assert!(with_dso_definitions(Some(&facts), &[(b"chosen".to_vec(), 1)]).is_none());
        assert_eq!(input_provided(Some(&facts), assignment), active);
    }
}

#[test]
fn source_command_indices_do_not_alias_assignment_identities() {
    use bald_script_early::{DefaultPhase, default_provided};
    let assignment = AssignId::from_u32(0);
    let facts = SortedFacts::new(vec![Defined {
        kind: FactKind::Default { command: 0, phase: DefaultPhase::After },
        assignment: None,
        boundary: 0,
        name: b"_end".to_vec(),
        value: true,
    }]);
    assert!(!default_provided(Some(&facts), assignment));
    assert!(!input_provided(Some(&facts), assignment));
    let mut facts = facts.into_vec();
    facts.push(Defined {
        kind: FactKind::Default { command: 2, phase: DefaultPhase::After },
        assignment: Some(assignment),
        boundary: 1,
        name: b"_end".to_vec(),
        value: true,
    });
    let facts = SortedFacts::new(facts);
    assert!(default_provided(Some(&facts), assignment));
    assert!(!input_provided(Some(&facts), assignment));
    let mut facts = facts.into_vec();
    facts[1].kind = FactKind::Default { command: 2, phase: DefaultPhase::Before };
    assert!(!default_provided(Some(&SortedFacts::new(facts)), assignment));
}

#[test]
fn retained_dso_definitions_are_visible_before_and_after_their_input() {
    let assignment = AssignId::from_u32(9);
    for boundary in [0, 4, 8] {
        let facts = SortedFacts::new(vec![Defined {
            kind: FactKind::Defined,
            boundary,
            assignment: Some(assignment),
            name: b"provider".to_vec(),
            value: false,
        }]);
        let completed = with_dso_definitions(Some(&facts), &[(b"provider".to_vec(), 4)]).unwrap();
        assert!(completed[0].value);
        assert!(!input_provided(Some(&completed), assignment));
        assert!(with_dso_definitions(Some(&facts), &[(b"unrelated".to_vec(), 4)]).is_none());
    }
}

#[test]
fn pending_observations_stay_out_of_prefix_searches() {
    use bald_script_early::Observations;
    let (id, facts) = assignment_facts(b"chosen", true);
    let mut pending = Observations::new(Some(Box::new(facts)));
    for kind in [FactKind::Assignment, FactKind::Defined, FactKind::Reference] {
        pending.push(Defined { kind, assignment: Some(id), boundary: 0, name: b"another".to_vec(), value: true });
    }
    assert_eq!(pending.recorded(id, b"chosen"), Some(false));
    assert_eq!(pending.recorded(id, b"another"), None);
    let complete = pending.finish().unwrap();
    assert_eq!(bald_script_early::observed_defined(&complete, id, b"another"), Some(true));
    assert_eq!(bald_script_early::observed_defined(&complete, id, b"chosen"), Some(false));
    assert!(input_provided(Some(&complete), id));
    assert!(Observations::new(None).finish().is_none());
}

#[test]
fn reversed_prefix_remains_searchable_and_reuses_storage_at_publication() {
    use bald_script_early::{Observations, observed_defined};
    let id = AssignId::from_u32(1);
    let fact =
        |kind, name: &[u8], value| Defined { kind, assignment: Some(id), boundary: 1, name: name.to_vec(), value };
    let mut rows = Vec::with_capacity(6);
    rows.extend([
        fact(FactKind::Defined, b"z", true),
        fact(FactKind::Reference, b"z", false),
        fact(FactKind::Defined, b"a", false),
    ]);
    let data = rows.as_ptr();
    let initial = Box::new(SortedFacts::new(rows));
    let slot = std::ptr::from_ref(&*initial);
    let mut pending = Observations::new(Some(initial));
    pending.append([fact(FactKind::Provide, b"z", false), fact(FactKind::Defined, b"m", true)]);
    assert_eq!(pending.recorded(id, b"z"), Some(true));
    assert_eq!(pending.recorded(id, b"m"), None);
    let complete = pending.finish().unwrap();
    assert_eq!(std::ptr::from_ref(&*complete), slot);
    assert_eq!(complete.as_ptr(), data);
    assert_eq!(observed_defined(&complete, id, b"m"), Some(true));
    assert_eq!(observed_defined(&complete, id, b"z"), Some(true));
    assert!(!input_provided(Some(&complete), id));

    let mut fresh = Observations::new(None);
    fresh.append([fact(FactKind::Defined, b"z", true), fact(FactKind::Defined, b"a", false)]);
    assert_eq!(fresh.recorded(id, b"z"), None);
    let published = fresh.finish().unwrap();
    assert_eq!(observed_defined(&published, id, b"z"), Some(true));
    assert_eq!(observed_defined(&published, id, b"a"), Some(false));
}
