#![cfg(kani)]
#![allow(dead_code, reason = "exercise the private weak definition policy")]
use bald_macho_incr_live::ObjectMap;

mod weak {
    // Only the decision to fall back matters here. Leave the error
    // strings out of the solver while keeping the arguments type checked.
    macro_rules! format {
        ($($arg:tt)*) => {{
            let _ = format_args!($($arg)*);
            String::new()
        }};
    }
    include!("../src/weak.rs");

    #[kani::proof]
    fn subtracting_changed_copies_preserves_exact_visibility_counts() {
        let (hidden, shown, gone_hidden, gone_shown): (u32, u32, u32, u32) = kani::any();
        kani::assume(hidden.checked_add(shown).is_some());
        kani::assume(gone_hidden <= hidden && gone_shown <= shown);
        let rest = Copies::subtract((hidden + shown, shown), (gone_hidden + gone_shown, gone_shown));
        assert_eq!(rest.was_visible, shown != 0);
        assert_eq!(rest.visible, shown - gone_shown);
        assert_eq!(rest.copies - rest.visible, hidden - gone_hidden);
        kani::cover!(rest.was_visible && rest.visible == 0 && rest.copies > 0, "only hidden copies survive");
    }

    // One unchanged definition and two changed weak definitions. The
    // previous winner was either strong or the earliest previous weak.
    #[kani::proof]
    #[kani::unwind(3)]
    fn accepted_winner_agrees_with_fresh_link_order() {
        let (kept, prior): (u32, u32) = kani::any();
        let (strong, was_visible, kept_visible, a, b, uncertain): (bool, bool, bool, bool, bool, bool) = kani::any();
        kani::assume(kept < 3 && prior < 3 && (strong || prior <= kept));
        kani::assume(!kept_visible || was_visible);
        let global = Global {
            name: "w",
            definer: NonMaxU32::new(prior),
            flags: if strong { 0 } else { GlobalState::WEAK },
            addr: 8,
        };
        let retained_strong = strong && kept == prior;
        let rest = Outside { was_visible, copies: u32::from(!retained_strong), visible: u32::from(kept_visible) };
        let visible = rest.visible != 0 || a || b;
        let owner = |i: usize| i + usize::from(i >= kept as usize);
        let mut retained = false;
        let result = elect(
            Some(global),
            rest,
            visible,
            &[(0, 1), (1, 2)],
            |d| d != kept,
            owner,
            |_, _| uncertain,
            |def| {
                assert!(matches!(def, Def::Common { addr: 8 }));
                retained = true;
            },
        );
        if let Ok(winner) = result {
            assert_eq!(retained, winner.is_none());
            let rank = winner.map_or(kept as usize, |(i, _)| owner(i));
            assert_eq!(rank, if retained_strong { kept as usize } else { 0 });
            if retained && !strong {
                assert_eq!(was_visible, kept_visible || a || b);
                assert!(!uncertain);
            }
        }
        kani::cover!(retained && !strong, "retained weak winner");
        kani::cover!(retained && kept == 2, "later strong winner");
        kani::cover!(matches!(result, Ok(Some(_))), "changed weak winner");
        kani::cover!(result.is_err() && prior == kept && !strong && kept > 0, "earlier challenger");
    }
}
