mod proofs {
    use super::{ClaimMode, ClaimedFile};
    use bald_lto_abi::{LDPK_DEF, LDPK_UNDEF, LocalHandle, PluginId, PluginSym};
    use bald_lto_comdat::Place;

    // Model only set membership and removal on the two names. The visibility
    // merge, probe checks and reference filtering use the production function.
    struct FxHashSet<T>([Option<T>; 2]);

    impl<T> FromIterator<T> for FxHashSet<T> {
        fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
            let mut items = iter.into_iter();
            let slots = [items.next(), items.next()];
            assert!(items.next().is_none());
            Self(slots)
        }
    }

    impl FxHashSet<&[u8]> {
        fn contains(&self, name: &[u8]) -> bool {
            self.0[0] == Some(name) || self.0[1] == Some(name)
        }

        fn remove(&mut self, name: &[u8]) {
            for slot in &mut self.0 {
                if *slot == Some(name) {
                    *slot = None;
                }
            }
        }
    }

    struct NativeSymbols<'a> {
        references: FxHashSet<&'a [u8]>,
    }

    include!("../../src/dso.rs");

    fn claim(handle: usize, mode: ClaimMode, name: &[u8], kind: u8, visibility: u8) -> ClaimedFile<'static> {
        ClaimedFile {
            id: PluginId(0).claim(LocalHandle(handle)),
            name: "ir",
            position: Place::at(handle),
            symbols: vec![PluginSym { name: name.to_vec(), kind, visibility, size: 0, has_comdat: false }],
            mode,
            excluded: false,
        }
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn only_dso_references_to_nonexportable_claims_are_removed() {
        let definition = kani::any::<u8>() & 3;
        let mention = kani::any::<u8>() & 3;
        let same: bool = kani::any();
        let loaded: bool = kani::any();
        let native_use: bool = kani::any();
        let mode = if loaded {
            ClaimMode::Loaded
        } else if kani::any() {
            ClaimMode::GccProbe
        } else {
            ClaimMode::LlvmProbe
        };
        let x = b"x".as_slice();
        let y = b"y".as_slice();
        let claimed = [
            claim(0, ClaimMode::Loaded, x, LDPK_DEF, definition),
            claim(1, mode, if same { x } else { y }, LDPK_UNDEF, mention),
        ];
        let mut native = NativeSymbols { references: FxHashSet([Some(x), Some(y)]) };
        let native_y: bool = kani::any();
        let mut dso_only = Vec::with_capacity(2);
        if !native_use {
            dso_only.push(x);
        }
        if !native_y {
            dso_only.push(y);
        }
        forget_hidden_dso_references(&mut native, &claimed, dso_only);

        // Default and protected visibility allow references from other DSOs.
        let visible = |v| v == 0 || v == 3;
        let exported = visible(definition) && (!loaded || !same || visible(mention));
        let keep_x = native_use || exported;
        let keep_y = native_y || same || !loaded || visible(mention);
        assert!(native.references.contains(x) == keep_x);
        assert!(native.references.contains(y) == keep_y);
        assert!(native.references.0 == [keep_x.then_some(x), keep_y.then_some(y)]);
        kani::cover!(!keep_x && !keep_y, "both hidden names removed from one reference set");
        kani::cover!(definition == 2 && !native_use, "hidden definition with a DSO reference only");
        kani::cover!(definition == 1 && native_use, "internal definition retained for native code");
        kani::cover!(visible(definition) && !exported, "loaded reference constrains the definition");
        kani::cover!(
            definition == 3 && same && !loaded && !visible(mention),
            "probe leaves protected definition visible"
        );
    }
}
