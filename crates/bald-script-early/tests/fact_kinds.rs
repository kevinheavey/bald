use bald_script_early::{Defined, FactKind, input_provided, name_provided, with_dso_definitions};
use bald_script_expr::AssignId;

fn assignment_facts(provided: &[u8], active: bool) -> (AssignId, Vec<Defined>) {
    let id = AssignId::from_u32(7);
    let fact =
        |kind, name: &[u8], value| Defined { kind, boundary: 4, assignment: Some(id), name: name.to_vec(), value };
    (id, vec![fact(FactKind::Defined, b"chosen", false), fact(FactKind::Provide, provided, active)])
}

#[test]
fn dso_definition_completion_does_not_activate_a_provide_observation() {
    let (assignment, facts) = assignment_facts(b"other", false);
    let completed = with_dso_definitions(Some(&facts), &[(b"chosen".to_vec(), 1)]).unwrap();
    assert!(completed[0].value);
    assert!(!completed[1].value);
    assert!(!input_provided(Some(&completed), assignment));
    assert!(!name_provided(Some(&completed), b"chosen"));
    let mut activated = completed;
    activated[1].value = true;
    assert!(input_provided(Some(&activated), assignment));
    assert!(name_provided(Some(&activated), b"other"));
    assert!(!input_provided(Some(&activated), AssignId::from_u32(8)));
    assert!(!name_provided(Some(&activated), b"missing"));
    activated[0].value = false;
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
    let mut facts = vec![Defined {
        kind: FactKind::Default { command: 0, phase: DefaultPhase::After },
        assignment: None,
        boundary: 0,
        name: b"_end".to_vec(),
        value: true,
    }];
    assert!(!default_provided(Some(&facts), assignment));
    assert!(!input_provided(Some(&facts), assignment));
    facts.push(Defined {
        kind: FactKind::Default { command: 2, phase: DefaultPhase::After },
        assignment: Some(assignment),
        boundary: 1,
        name: b"_end".to_vec(),
        value: true,
    });
    assert!(default_provided(Some(&facts), assignment));
    assert!(!input_provided(Some(&facts), assignment));
    facts[1].kind = FactKind::Default { command: 2, phase: DefaultPhase::Before };
    assert!(!default_provided(Some(&facts), assignment));
}

#[test]
fn retained_dso_definitions_are_visible_before_and_after_their_input() {
    let assignment = AssignId::from_u32(9);
    for boundary in [0, 4, 8] {
        let facts = vec![Defined {
            kind: FactKind::Defined,
            boundary,
            assignment: Some(assignment),
            name: b"provider".to_vec(),
            value: false,
        }];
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
