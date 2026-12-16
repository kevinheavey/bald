mod spelling {
    use super::{Definition, GlobalId, GlobalRecords, STB_GLOBAL, STB_LOCAL, STB_WEAK, Sym, symtab_record_unless};
    use bald_layout_assign_values::{FastGlobalOut, GlobalOut};
    use bald_resolve_types::Global;

    // Run the one-record job serially. The object has versioned symbols,
    // so it cannot contribute a parsed class. The global memo remains valid.
    struct Serial;
    impl Serial {
        fn iter_mut<'a, T>(&self, rows: &'a mut [T]) -> std::slice::IterMut<'a, T> {
            rows.iter_mut()
        }
    }
    struct Inherited {
        nodes: Vec<GlobalId>,
    }
    struct Resolution<'a> {
        globals: [Global<'a>; 1],
        inherited_version_nodes: Option<Inherited>,
    }
    mod bald_version_codes {
        pub fn class(_: bool, _: (), _: &super::Resolution<'_>, _: usize, _: &[u8]) -> Option<Option<()>> {
            None
        }
    }
    struct Script<'a> {
        spelling: &'a [u8],
        global: bool,
        bare: bool,
    }
    impl Script<'_> {
        fn classify_global<const REMEMBER: bool>(&self, globals: &[Global<'_>], i: usize) -> Option<()> {
            assert!(!REMEMBER && globals[i].name() == self.spelling);
            self.global.then_some(())
        }
        fn classify(&self, name: &[u8]) -> Option<()> {
            if name == b"f" {
                self.bare.then_some(())
            } else {
                assert!(name == self.spelling);
                self.global.then_some(())
            }
        }
    }

    #[allow(dead_code, reason = "Kani stub for the host memchr")]
    fn find(byte: u8, bytes: &[u8]) -> Option<usize> {
        bytes.iter().position(|&b| b == byte)
    }

    #[kani::proof]
    #[kani::stub(bald_byte_search::find, find)]
    #[kani::unwind(5)]
    fn version_memo_cannot_change_a_rewritten_symtab_binding() {
        let default: bool = kani::any();
        let global = if default { b"f@@V".as_slice() } else { b"f@V" };
        let keep: bool = kani::any();
        let lld: bool = kani::any();
        let fast: bool = kani::any();
        let defined: bool = kani::any();
        let binding = if kani::any() { STB_GLOBAL } else { STB_WEAK };
        let kind = kani::any::<u8>() & 15;
        let input = Sym {
            st_name: 0,
            st_info: binding << 4 | kind,
            st_other: 0,
            st_shndx: u16::from(defined),
            st_value: 0,
            st_size: 0,
        };
        let (symbol, name) = symtab_record_unless(input, global, false, lld, || keep);
        let strip = lld && !keep && (!defined || default);
        assert!(name == if strip { b"f".as_slice() } else { global });
        let records = &mut if fast {
            GlobalRecords::Fast(vec![Some(FastGlobalOut { symbol, name })])
        } else {
            GlobalRecords::General(vec![Some(GlobalOut { symbol, name, origin: None })])
        };
        let mut g = Global::undefined(global);
        if defined {
            g.def = Definition::LinkerDefined;
        }
        let resolution = &Resolution { globals: [g], inherited_version_nodes: None };
        let script = &Script { spelling: global, global: kani::any(), bare: kani::any() };
        let (par, files, cached_classes_current, hidden_local) = (Serial, (), true, false);
        include!("../../src/localize.rs");

        let actual = super::record_mut(records, GlobalId::from_usize_unchecked(0)).unwrap();
        let visible = if strip { script.bare } else { script.global };
        let expected = if defined && !visible { STB_LOCAL } else { binding };
        assert!(actual.binding() == expected);
        assert!(actual.st_info & 15 == kind);
        kani::cover!(defined && strip && script.global && !script.bare && fast, "bare spelling is local");
        kani::cover!(defined && strip && !script.global && script.bare && !fast, "bare spelling stays global");
        kani::cover!(defined && !strip && !script.global && script.bare, "literal spelling uses the memo");
        kani::cover!(
            defined && !default && lld && !keep && script.global != script.bare,
            "non-default definition keeps its suffix"
        );
        kani::cover!(!defined && strip && !script.bare, "imports retain their binding");
    }
}
