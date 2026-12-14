mod memo_proofs {
    use super::{ExportVersion, GlobalName, MatchPolicy};
    use std::sync::atomic::AtomicU32;
    // The two nodes are uniquely owned, with capacity for the new first node.
    struct Arc;
    impl Arc {
        fn make_mut<T>(value: &mut T) -> &mut T {
            value
        }
    }

    // A single thread with a stable two-row global table. Anonymous
    // mappings succeed and each allocation starts with two zero codes.
    mod memmap2 {
        use super::AtomicU32;
        #[derive(Default)]
        pub struct MmapMut(pub [AtomicU32; 2]);
        impl MmapMut {
            pub fn map_anon(bytes: usize) -> Result<Self, ()> {
                assert!(bytes == 8);
                Ok(Self::default())
            }
        }
    }
    struct MemoSlots(Option<memmap2::MmapMut>);
    impl MemoSlots {
        fn slots(&self) -> &[AtomicU32] {
            &self.0.as_ref().unwrap().0
        }
    }
    #[derive(Default)]
    struct GlobalMemo(std::cell::OnceCell<(usize, MemoSlots)>);
    #[derive(Clone, Default)]
    struct VersionNode {
        name: Option<Name>,
        id: u8,
    }
    #[derive(Clone)]
    struct Name;
    impl From<&str> for Name {
        fn from(_: &str) -> Self {
            Self
        }
    }
    #[derive(Default)]
    struct Nodes([VersionNode; 3]);
    impl Nodes {
        fn insert(&mut self, i: usize, node: VersionNode) {
            assert!(i == 0);
            self.0.swap(1, 2);
            self.0.swap(0, 1);
            self.0[0] = node;
        }
    }
    #[derive(Default)]
    struct Index(usize);
    impl Index {
        fn shift_nodes(&mut self) {
            self.0 += 1;
        }
    }
    #[derive(Default)]
    struct VersionScript {
        nodes: Nodes,
        exact_global: Index,
        exact_local: Index,
        exact_cpp_global: Index,
        exact_cpp_local: Index,
        default_node: Option<usize>,
        memo: GlobalMemo,
    }
    // One exact match in either named node, a local name or an unmatched
    // global. Pattern matching is supplied, but indexing, slot checks,
    // encoding, invalidation and both lookups are the production methods.
    impl VersionScript {
        fn classify_with(&self, name: &[u8], _: bool, _: MatchPolicy) -> Option<ExportVersion> {
            match name[0] {
                0 | 1 => Some(ExportVersion::Node(self.exact_global.0 + usize::from(name[0]))),
                2 => None,
                _ => Some(self.default_node.map_or(ExportVersion::Base, ExportVersion::Node)),
            }
        }
    }
    include!("../../src/memo.rs");
    #[kani::proof]
    #[kani::unwind(4)]
    fn default_insertion_reclassifies_cached_global_rows() {
        let mut script = VersionScript::default();
        script.nodes.0[0].id = 1;
        script.nodes.0[1].id = 2;
        let first = [kani::any::<u8>() & 3];
        let second = [kani::any::<u8>() & 3];
        let names = [first.as_slice(), second.as_slice()];
        let i = usize::from(kani::any::<bool>());
        let before = script.classify_global::<true>(&names, i);
        assert!(script.memo.0.get().is_some());
        let fresh = script.with_default_version("d");
        assert!(fresh.nodes.0[0].name.is_some());
        assert!(fresh.nodes.0[1].id == 1 && fresh.nodes.0[2].id == 2);
        let j = usize::from(kani::any::<bool>());
        let classify = |code| match code {
            0 => Some(ExportVersion::Node(1)),
            1 => Some(ExportVersion::Node(2)),
            2 => None,
            _ => Some(ExportVersion::Node(0)),
        };
        let expected = classify(names[j][0]);
        let read = fresh.classify_global::<false>(&names, j);
        assert!(read == expected);
        assert!(fresh.classify_global::<true>(&names, j) == expected);
        assert!(fresh.classify_global::<false>(&names, j) == expected);
        // Another table of the same length may request the same slot.
        // It must neither read the warmed row nor replace its classification.
        let other = [names[1], names[0]];
        let alternate = classify(other[j][0]);
        assert!(fresh.classify_global::<false>(&other, j) == alternate);
        assert!(fresh.classify_global::<true>(&other, j) == alternate);
        assert!(fresh.classify_global::<false>(&names, j) == expected);
        kani::cover!(alternate != expected, "same index in another table has a different class");
        kani::cover!(i == j && before == Some(ExportVersion::Node(1)), "second cached node shifted");
        kani::cover!(i == j && before == Some(ExportVersion::Base), "base export takes default");
        kani::cover!(i == j && before.is_none(), "hidden name remains hidden");
        kani::cover!(i != j && before != expected, "independent global slot");
    }
}
