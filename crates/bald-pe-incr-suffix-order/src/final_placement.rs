use super::{Namespace, Span, SubsectionName, ordered, widen};

// After begin clears the middle owner, zero or more writes may precede this one.
// The four runs and their one-byte keys are fixed. An existing suffix
// must never insert a new run. Keep the actual per-owner span vectors.
pub struct Runs([Run; 4]);
struct Run {
    out: u32,
    namespace: [u8; 1],
    suffix: [u8; 1],
    spans: Vec<Span>,
    bounds: Option<(u64, u64)>,
}

impl Run {
    fn new(_: u32, _: SubsectionName<'_>, _: Vec<Span>) -> Self {
        unreachable!()
    }
}

trait Existing {
    fn insert(&mut self, at: usize, run: Run);
}

impl Existing for [Run; 4] {
    fn insert(&mut self, _: usize, _: Run) {
        unreachable!()
    }
}

fn run(namespace: u8, suffix: u8, span: Option<Span>) -> Run {
    let mut spans = Vec::with_capacity(1);
    if let Some(span) = span {
        spans.push(span);
    }
    Run { out: 1, namespace: [namespace], suffix: [suffix], spans, bounds: span.map(|(_, start, end)| (start, end)) }
}

// X192 checks publication into the same fixed set of existing suffixes.
impl Runs {
    pub fn for_publication_proof(owner: u32) -> Self {
        Self([
            run(b'a', b'a', None),
            run(b'b', b'a', Some((owner ^ 1, 0, 8))),
            run(b'b', b'm', None),
            run(b'b', b'z', Some((owner ^ 2, 24, 32))),
        ])
    }

    pub fn published_span(&self, out: u32, owner: u32) -> Option<Span> {
        let [other, lower, middle, upper] = &self.0;
        assert!(other.spans.is_empty() && other.bounds.is_none());
        assert!(lower.spans.as_slice() == [(owner ^ 1, 0, 8)] && lower.bounds == Some((0, 8)));
        assert!(upper.spans.as_slice() == [(owner ^ 2, 24, 32)] && upper.bounds == Some((24, 32)));
        assert!(middle.out == out && middle.namespace == [b'b'] && middle.suffix == [b'm']);
        assert!(middle.spans.len() <= 1);
        let span = middle.spans.first().copied();
        assert!(middle.bounds == span.map(|(_, start, end)| (start, end)));
        span
    }
}

fn order_error(_: &[u8], _: &[u8]) -> String {
    String::new()
}

include!("placement.rs");

fn span(owner: u32) -> Span {
    let (start, end) = kani::any();
    kani::assume(start <= end);
    (owner, start, end)
}

#[kani::proof]
#[kani::unwind(5)]
fn final_grown_placement_preserves_both_markers() {
    let other = span(0);
    let lower = span(1);
    let old = span(2);
    let upper = span(3);
    kani::assume(lower.2 <= old.1 && old.2 <= upper.1);
    // Induction state for one owner. The run is empty just after begin,
    // or holds the hull of any nonempty prefix of accepted contributions.
    let occupied: bool = kani::any();
    let mut runs = Runs([
        run(b'a', b'a', Some(other)),
        run(b'b', b'a', Some(lower)),
        run(b'b', b'm', occupied.then_some(old)),
        run(b'b', b'z', Some(upper)),
    ]);
    let (_, start, end) = span(2);

    let accepted = place(&mut runs, 2, 1, (b"b$m", 0), start, end).is_ok();
    assert!(accepted == (lower.2 <= start && end <= upper.1));
    assert!(runs.0.len() == 4);
    assert_eq!(runs.0[0].spans.as_slice(), &[other]);
    assert_eq!(runs.0[1].spans.as_slice(), &[lower]);
    assert_eq!(runs.0[3].spans.as_slice(), &[upper]);
    let middle = &runs.0[2];
    let expected = match (occupied, accepted) {
        (false, false) => None,
        (false, true) => Some((start, end)),
        (true, false) => Some((old.1, old.2)),
        (true, true) => Some((old.1.min(start), old.2.max(end))),
    };
    assert!(middle.bounds == expected);
    assert!(middle.spans.len() == usize::from(expected.is_some()));
    if let Some((lo, hi)) = expected {
        assert_eq!(middle.spans[0], (2, lo, hi));
    }
    // What would the next placement see in the gap just above the grown section?
    let point: u64 = kani::any();
    let allowed = fits(&runs, 1, (b"b$n", 0), point, 0);
    assert!(allowed == (lower.2 <= point && point <= upper.1 && expected.is_none_or(|(_, hi)| point >= hi)));
    kani::cover!(occupied && accepted && end < old.2 && start < old.1, "extend left and preserve right edge");
    kani::cover!(occupied && !accepted && point < old.2, "refusal retains the earlier constraint");
    kani::cover!(
        !occupied && accepted && start < other.2 && end == upper.1,
        "ignore the other namespace at the upper boundary"
    );
    kani::cover!(!occupied && accepted && start == lower.2 && end > old.2, "grow at the lower boundary");
    kani::cover!(!accepted && start < lower.2 && end <= upper.1, "cross the lower marker");
    kani::cover!(!accepted && start > upper.2, "reserve past the upper marker");
}
