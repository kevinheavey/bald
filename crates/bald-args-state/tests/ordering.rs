#![cfg(kani)]

use bald_args_state::ordering::{OrderFile, Requests};
use bald_call_graph_types::CallGraphProfileSort;

#[kani::proof]
#[kani::unwind(5)]
fn file_requests_conflict_by_kind_and_only_read_the_active_winner() {
    // The reference model records which kinds occurred, independently
    // of the production transition and the paths' contents.
    let mut request = Requests::default();
    let mut symbols = None;
    let mut graph = None;
    for path in ["a", "b", ""] {
        if kani::any() {
            if kani::any() {
                request.symbols(path);
                symbols = Some(path);
            } else {
                request.call_graph(path);
                graph = Some(path);
            }
        }
    }
    let enabled: bool = kani::any();
    let sort = if enabled { CallGraphProfileSort::Hfsort } else { CallGraphProfileSort::None };
    let result = request.take(sort);
    match (symbols, graph) {
        (Some(_), Some(_)) => assert!(matches!(result, Some(OrderFile::Conflict))),
        (Some(expected), None) => {
            assert!(matches!(&result, Some(OrderFile::Symbols(path)) if &**path == expected));
        }
        (None, Some(expected)) if enabled => {
            assert!(matches!(&result, Some(OrderFile::CallGraph(path)) if &**path == expected));
        }
        (None, _) => assert!(result.is_none()),
    }
    assert!(request.take(sort).is_none());
    kani::cover!(!enabled && symbols.is_some() && graph.is_some());
    kani::cover!(enabled && graph == Some("") && symbols.is_none());
    kani::cover!(symbols == Some("b") && graph.is_none());
    kani::cover!(!enabled && graph.is_some() && symbols.is_none());
}
