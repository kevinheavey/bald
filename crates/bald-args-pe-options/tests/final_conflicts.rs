use bald_args_pe_options::slash::{Flags, finish};
use bald_args_state::ParseState;
use bald_call_graph_types::NamedCallGraphEdge;

/// Every pair of requests that `/fixed` and `/dynamicbase` can leave.
#[test]
fn relocation_conflict_precedes_incompatible_ordering_requests() {
    for fixed in [false, true] {
        for dynamic in [None, Some(false), Some(true)] {
            let mut state = ParseState::default();
            state.common.args.output_explicit = true;
            state.pe.lld_link = true;
            state.pe.fixed = fixed;
            state.pe.dynamic_base = dynamic;
            state.pe.order = vec!["hot".into()];
            state.optimization.args.call_graph_order = vec![NamedCallGraphEdge::new("a", "b", 1)];
            let error = finish(&mut state, Flags::default()).unwrap_err().to_string();
            assert_eq!((state.pe.fixed, state.pe.dynamic_base), (fixed, dynamic));
            assert_eq!(
                error,
                if fixed && dynamic == Some(true) {
                    "/FIXED must not be specified with /DYNAMICBASE"
                } else {
                    "/order and /call-graph-order-file may not be used together"
                }
            );
        }
    }
}
