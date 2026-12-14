mod outcome {
    // A successful attempt owns the cached sequence. Give each diagnostic
    // an opaque tag so equal messages remain observable as distinct events.
    struct Cache {
        warnings: Vec<u8>,
    }
    struct Changes {
        cache: Cache,
    }
    struct Attempt {
        began: Clock,
        changes: Changes,
    }
    struct Clock(u32);
    impl Clock {
        fn elapsed(&self) -> u32 {
            self.0
        }
    }
    #[derive(Default)]
    struct Record(Option<(u32, Option<u8>)>);
    impl Record {
        fn placed(&mut self, elapsed: u32) {
            assert!(self.0.replace((elapsed, None)).is_none());
        }
        fn refused_for(&mut self, elapsed: u32, reason: &u8) {
            assert!(self.0.replace((elapsed, Some(*reason))).is_none());
        }
    }
    struct Sink(Vec<u8>);
    impl Sink {
        fn replay_warning(&mut self, warning: &u8) {
            self.0.push(*warning);
        }
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn placement_success_replays_the_retained_sequence_once() {
        let warnings: [u8; 4] = kani::any();
        let count: usize = kani::any();
        kani::assume(count <= warnings.len());
        let elapsed: u32 = kani::any();
        let refusal: Option<u8> = kani::any();
        let cache = Cache { warnings: warnings[..count].to_vec() };
        let attempt = Attempt { began: Clock(elapsed), changes: Changes { cache } };
        let placed = refusal.map_or(Ok(()), Err);
        let mut spaced = Record::default();
        // A prior diagnostic must survive both a refusal and a replay.
        let prior: Option<u8> = kani::any();
        let mut diagnostics = Sink(Vec::with_capacity(5));
        diagnostics.0.extend(prior);
        let start = usize::from(prior.is_some());
        include!("../../src/outcome.rs");

        assert!(spaced.0 == Some((elapsed, refusal)));
        let replayed = if refusal.is_none() { count } else { 0 };
        let expected = start + replayed;
        assert!(diagnostics.0.len() == expected);
        assert!(diagnostics.0[..start] == *prior.as_slice());
        assert!(diagnostics.0[start..] == warnings[..replayed]);
        kani::cover!(replayed == 4 && prior == Some(warnings[0]), "append all four even after identical text");
        kani::cover!(count == 3 && refusal.is_some(), "declined attempt leaves the full link to report warnings");
        kani::cover!(count == 0 && refusal.is_none(), "success without warnings");
        kani::cover!(
            count == 3 && refusal.is_none() && warnings[0] == warnings[2] && warnings[0] != warnings[1],
            "interleaved duplicate text"
        );
    }
}
