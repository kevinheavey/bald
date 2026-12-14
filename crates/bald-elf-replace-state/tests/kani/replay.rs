mod replay {
    use super::Identity;
    use std::cell::{Cell, OnceCell};

    // Sequential model with one existing target. Project vector storage
    // and synchronization only, leaving acceptance and commit unchanged.
    #[derive(Default)]
    struct Slot<T>(Option<T>);
    impl<T> std::ops::Deref for Slot<T> {
        type Target = [T];
        fn deref(&self) -> &Self::Target {
            self.0.as_slice()
        }
    }
    impl<T> std::ops::DerefMut for Slot<T> {
        fn deref_mut(&mut self) -> &mut Self::Target {
            self.0.as_mut_slice()
        }
    }
    impl<T> Slot<T> {
        fn insert(&mut self, _: usize, _: T) {
            unreachable!("the accepted delta belongs to an existing group")
        }
    }
    #[derive(Default)]
    pub(super) struct Proof {
        aliases: Slot<(Identity, u32)>,
        groups: Slot<(u32, u32, bool)>,
    }
    type Deltas = [(u32, i32, Option<Identity>); 1];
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
        kani::assume(saved > 0 && delta != 0);

        // GNU PIE with a symbol table, after a non-null archive replay.
        // A generation-validated single target and an accepted, already
        // grouped delta stand in for file I/O and call classification.
        let empty = Session::default();
        let cached = Ok(Session {
            proof: Proof { aliases: Slot(Some(((1, 2, 3), 0))), groups: Slot(Some((0, saved, false))) },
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
        drop(Changes { owner: session, deltas: [(0, 1, None)] });
        Changes { owner: session, deltas: [(0, delta, None)] }.accept().unwrap();
        let committed = finish(Some(cached), empty).unwrap().unwrap().commit();
        let count = committed.groups.first().map(|group| group.1);
        assert!(count == Some(total as u32));
        assert!(committed.aliases.0 == Some(((1, 2, 3), 0)));
        kani::cover!(named == 0 && delta < 0 && total == 0, "replayed owner drops last call");
        kani::cover!(named == 0 && delta > 0, "replayed owner adds calls");
        kani::cover!(named == 0 && delta < 0 && total > 0, "other calls remain");
        kani::cover!(named != 0, "initial ownership");
    }
}
