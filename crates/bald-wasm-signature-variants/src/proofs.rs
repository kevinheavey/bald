use super::{Binding, transition};
use Binding::{Defined, Undefined};

fn binding() -> Binding {
    let weak = kani::any();
    if kani::any() { Defined { weak } } else { Undefined { weak, called: kani::any() } }
}

fn retained(binding: Binding) -> bool {
    !matches!(binding, Undefined { called: false, .. })
}

fn demanded(binding: Binding) -> bool {
    matches!(binding, Undefined { weak: false, .. })
}

// Project any valid prefix onto the primary, a lookup of the incoming
// signature, and an arbitrary existing slot. Class IDs are unique and
// an uncalled undefined symbol can only occur alone. A successful
// lookup supplies the slot for that class; the search itself is not
// modeled here.
#[kani::proof]
fn signature_history_preserves_demand_and_unrelated_variants() {
    let len: usize = kani::any();
    kani::assume(len < usize::MAX);
    let index: usize = kani::any();
    let primary: u32 = kani::any();
    let old = binding();
    let class: u32 = kani::any();
    let found: Option<usize> = kani::any();
    let prior = binding();
    let slot: usize = kani::any();
    let watched = (kani::any::<u32>(), binding());
    if len == 0 {
        kani::assume(found.is_none());
    } else {
        kani::assume(index < len && slot < len);
        kani::assume((class == primary) == (found == Some(index)));
        if let Some(hit) = found {
            kani::assume(hit < len);
            kani::assume(hit != index || prior == old);
            kani::assume(len == 1 || retained(prior));
        }
        kani::assume((watched.0 == primary) == (slot == index));
        kani::assume((watched.0 == class) == (found == Some(slot)));
        kani::assume(slot != index || watched.1 == old);
        kani::assume(found != Some(slot) || watched.1 == prior);
        kani::assume(len == 1 || (retained(old) && retained(watched.1)));
    }
    let incoming = binding();
    let head = (len != 0).then_some((index, (primary, old)));
    let update = transition(head, len, (class, incoming), || found);
    let count = len + usize::from(update.append);
    assert!(update.primary < count);
    if update.append {
        assert!(found.is_none());
        assert!(len == 0 || retained(incoming));
    }
    if let Some((target, entry)) = update.rewrite {
        assert!(target < len);
        // Only a disposable singleton may change class in place.
        if target == slot && entry.0 != watched.0 {
            assert!(len == 1 && !retained(old) && found.is_none());
        }
    }
    if len != 0 {
        let after = update.rewrite.filter(|&(i, _)| i == slot).map_or(watched, |(_, entry)| entry);
        assert!(count == 1 || retained(after.1));
        if slot != update.primary {
            assert!(after == watched);
        }
    }

    // Read the resulting primary from the edit, or the unchanged slot
    // selected by it. No untouched class may become primary by accident.
    let selected = if update.primary == len {
        (class, incoming)
    } else if let Some((_, entry)) = update.rewrite.filter(|&(i, _)| i == update.primary) {
        entry
    } else if update.primary == index {
        (primary, old)
    } else {
        assert!(found == Some(update.primary));
        (class, prior)
    };
    match incoming {
        Defined { weak } => {
            let resurrected = weak && matches!(old, Defined { .. }) && found.is_some() && demanded(prior);
            assert!(selected.0 == class);
            assert!(demanded(selected.1) == resurrected);
            let keep_existing = weak && matches!(old, Defined { .. }) && found.is_some();
            assert!(selected.1 == if keep_existing { prior } else { incoming });
            assert!(update.append == (len == 0 || (retained(old) && found.is_none())));
            kani::cover!(resurrected && len > 100 && slot != index && found != Some(slot));
            kani::cover!(!weak && found.is_some() && demanded(prior) && !demanded(selected.1));
        }
        Undefined { weak, called } => {
            let replaces = len == 0 || (!retained(old) && called && class != primary);
            let expected = if replaces { !weak } else { demanded(old) || (!weak && matches!(old, Undefined { .. })) };
            assert!(demanded(selected.1) == expected);
            // Future offers also depend on whether a distinct direct call
            // was remembered, even if it leaves current demand unchanged.
            assert!(update.append == (len == 0 || (retained(old) && called && found.is_none())));
            if replaces {
                assert!(selected == (class, incoming));
            } else {
                assert!(update.primary == index && selected.0 == primary);
                match old {
                    Undefined { called: was_called, .. } => {
                        assert!(selected.1 == Undefined { weak: !expected, called: was_called || called });
                    }
                    Defined { .. } => assert!(selected.1 == old),
                }
            }
            kani::cover!(len == 0 && demanded(selected.1));
            kani::cover!(len > 1 && update.append && update.rewrite.is_some());
            kani::cover!(len == 1 && replaces && !update.append);
        }
    }
}
