//! Which output section holds an address.

/// The address ranges of output sections, in layout order.
pub struct Spans {
    spans: Vec<(u64, u64)>,
    /// Whether neither the starts nor the ends ever go down.
    ascending: bool,
}

impl Spans {
    /// Of sections given by where each starts and ends.
    pub fn new(spans: impl Iterator<Item = (u64, u64)>) -> Self {
        let spans: Vec<_> = spans.collect();
        let ascending = spans.is_sorted_by(|a, b| a.0 <= b.0 && a.1 <= b.1);
        Self { spans, ascending }
    }

    /// The first section that `address` is in.
    pub fn holding(&self, address: u64) -> Option<usize> {
        let holds = |&(start, end): &(u64, u64)| start <= address && address < end;
        if !self.ascending {
            return self.spans.iter().position(holds);
        }
        // If this one starts after `address`, so do all that follow.
        let first = self.spans.partition_point(|&(_, end)| end <= address);
        self.spans.get(first).filter(|span| holds(span)).map(|_| first)
    }
}

#[test]
fn the_first_section_that_holds_an_address_is_found() {
    let mut state = 1u32;
    let mut random = |below: u64| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        u64::from(state >> 16) % below
    };
    let mut ascending = 0;
    for case in 0..500 {
        // Every third case has sections out of order, and all have empty
        // ones, gaps and ones that reach over the next.
        let mut at = 0;
        let spans: Vec<(u64, u64)> = (0..1 + random(20))
            .map(|_| {
                at = if case % 3 == 0 { random(60) } else { at + random(5) };
                (at, at + random(4) + random(4))
            })
            .collect();
        let sections = Spans::new(spans.iter().copied());
        ascending += usize::from(sections.ascending);
        for address in 0..80 {
            let first = spans.iter().position(|&(start, end)| start <= address && address < end);
            assert_eq!(sections.holding(address), first, "{address} in {spans:?}");
        }
    }
    assert!((50..450).contains(&ascending));
}
