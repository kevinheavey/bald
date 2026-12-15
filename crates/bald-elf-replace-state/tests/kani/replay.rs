mod replay {
    use super::Identity;
    use std::cell::{Cell, OnceCell};

    // Sequential model with one or two existing targets. Project vector storage
    // and synchronization only, leaving acceptance and commit unchanged.
    #[derive(Default)]
    struct Slots<T>([T; 2], usize);
    impl<T> std::ops::Deref for Slots<T> {
        type Target = [T];
        fn deref(&self) -> &Self::Target {
            &self.0[..self.1]
        }
    }
    impl<T> std::ops::DerefMut for Slots<T> {
        fn deref_mut(&mut self) -> &mut Self::Target {
            &mut self.0[..self.1]
        }
    }
    impl<T> Slots<T> {
        fn push(&mut self, _: T) {
            unreachable!("existing groups only")
        }
        fn insert(&mut self, _: usize, _: T) {
            unreachable!("the accepted delta belongs to an existing group")
        }
    }
    #[derive(Default)]
    pub(super) struct Proof {
        aliases: Slots<(Identity, u32)>,
        groups: Slots<(u32, u32, bool)>,
    }
    struct Deltas {
        existing: Slots<(usize, u32)>,
        fresh: Slots<(u32, u32, Identity)>,
    }
    #[derive(Default)]
    pub(super) struct Session {
        proof: Proof,
        pending: OnceCell<Deltas>,
    }
    struct Changes<'a> {
        owner: &'a Session,
        deltas: Deltas,
    }
    pub(super) struct Update(Proof, Deltas);
    include!("../../src/calls/apply.rs");
    include!("../../../bald-elf-replace-relink/src/calls.rs");

    #[kani::proof]
    #[kani::unwind(3)]
    fn replay_commits_the_accepted_delta_against_the_saved_count() {
        let named: usize = kani::any();
        let saved: u32 = kani::any();
        let delta: i32 = kani::any();
        let total = i64::from(saved) + i64::from(delta);
        kani::assume((0..=i64::from(u32::MAX)).contains(&total));
        kani::assume(delta != 0);
        // Zero is a valid saved count after a previous removal. Check
        // both isolation and a second update in the same accepted batch.
        let pair: bool = kani::any();
        let update_both = pair && kani::any();
        let count = 1 + usize::from(pair);
        let (second, change): (u32, i32) = kani::any();
        let next = i64::from(second) + i64::from(change);
        kani::assume(!update_both || (change != 0 && (0..=i64::from(u32::MAX)).contains(&next)));
        let fixed: bool = kani::any();
        let aliases = [((1, 2, 3), 0), ((4, 5, 6), 1)];

        // GNU PIE with a symbol table, after a non-null archive replay.
        // Generation-validated targets and accepted, already
        // grouped deltas stand in for file I/O and call classification.
        let empty = Session::default();
        let cached = Ok(Session {
            proof: Proof {
                aliases: Slots(aliases, count),
                groups: Slots([(0, saved, false), (1, second, fixed)], count),
            },
            pending: OnceCell::new(),
        });
        let reads = Cell::new(0);
        let load = || {
            reads.set(reads.get() + 1);
            &cached
        };
        let start = initial(true, named != 0, &empty, load).unwrap();
        assert!(reads.get() == i32::from(named != 0));
        let session = replayed(true, named, start, load).unwrap();
        let observed = session.proof().groups.first().map(|group| group.1);
        assert!(observed == Some(saved));
        assert!(reads.get() == 1);

        // Rejecting the first attempt must leave the session reusable.
        drop(Changes { owner: session, deltas: Deltas { existing: Slots([(0, 1); 2], 1), fresh: Slots::default() } });
        let updated = saved.checked_add_signed(delta).unwrap();
        let other = if update_both { second.checked_add_signed(change).unwrap() } else { second };
        let deltas = Deltas {
            existing: Slots([(0, updated), (1, other)], 1 + usize::from(update_both)),
            fresh: Slots::default(),
        };
        Changes { owner: session, deltas }.accept().unwrap();
        let committed = finish(Some(cached), empty).unwrap().unwrap().commit();
        assert!(committed.groups.len() == count && committed.aliases.len() == count);
        assert!(committed.groups[0] == (0, total as u32, false));
        assert!(committed.aliases[0] == aliases[0]);
        if pair {
            let expected = if update_both { next as u32 } else { second };
            assert!(committed.groups[1] == (1, expected, fixed));
            assert!(committed.aliases[1] == aliases[1]);
        }
        kani::cover!(update_both && saved == 0 && next == 0, "one group revives while another loses its last caller");
        kani::cover!(pair && !update_both && second > 0, "untouched group remains live");
        kani::cover!(named == 0 && delta < 0 && total == 0, "replayed owner drops last call");
        kani::cover!(named == 0 && delta > 0, "replayed owner adds calls");
        kani::cover!(named == 0 && delta < 0 && total > 0, "other calls remain");
        kani::cover!(named != 0, "initial ownership");
    }
}
