mod binary_proofs {
    use super::{Base, BinOp, Evaluator, SectionRef, Val};

    struct Sections(bool);
    impl bald_script_env::BaseEnv for Sections {
        fn lld(&self) -> bool {
            self.0
        }
        fn dot(&self) -> u64 {
            0
        }
        fn symbol(&self, _: &[u8]) -> Option<u64> {
            None
        }
        fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
            None
        }
        fn section_ref(&self, section: &SectionRef) -> Option<(u64, u64)> {
            match section {
                SectionRef::Output(0) => Some((0x100, 7)),
                SectionRef::Output(1) => Some((0x200, 9)),
                _ => None,
            }
        }
        fn headers_size(&self) -> u64 {
            0
        }
        fn max_page_size(&self) -> u64 {
            0
        }
        fn common_page_size(&self) -> u64 {
            0
        }
    }

    // Indices in the tables are number, location, section 0 and section 1.
    // A is absolute and E means LLD rejects adding two sections outside DATA.
    const N: usize = 0;
    const L: usize = 1;
    const X: usize = 2;
    const Y: usize = 3;
    const A: usize = 4;
    const E: usize = 5;
    fn base(i: usize) -> Base {
        match i {
            N => Base::Number,
            L => Base::Location,
            X => Base::Section(SectionRef::Output(0)),
            Y => Base::Section(SectionRef::Output(1)),
            A => Base::Absolute,
            _ => unreachable!(),
        }
    }

    // The operator helper also implements division. A divide-by-zero
    // diagnostic must be unreachable for both selected operators.
    #[allow(dead_code, reason = "named by kani::stub")]
    fn division_error(_: impl std::error::Error + Send + Sync + 'static) -> bald_error::Diagnostic {
        unreachable!()
    }

    #[kani::proof]
    #[kani::stub(bald_error::Diagnostic::invalid_input_cause, division_error)]
    #[kani::unwind(4)]
    fn add_sub_bases_and_wrapped_coordinates() {
        let (lld, add, data, a, b): (bool, bool, bool, u64, u64) = kani::any();
        let i = kani::any_where(|i: &usize| *i < 4);
        let j = kani::any_where(|j: &usize| *j < 4);
        let table = match (lld, add) {
            (false, true) => [[N, A, X, Y], [A, N, X, Y], [X, X, N, N], [Y, Y, N, N]],
            (false, false) => [[N, N, X, Y], [A, N, X, Y], [X, X, N, N], [Y, Y, N, N]],
            (true, true) => [[A, A, X, Y], [A, A, X, Y], [X, X, E, E], [Y, Y, E, E]],
            (true, false) => [[N, N, A, A], [L, L, A, A], [X, X, A, A], [Y, Y, A, A]],
        };
        let mut expected = table[i][j];
        if expected == E && data {
            expected = i;
        }
        let sections = Sections(lld);
        let mut evaluator = Evaluator::new(&sections, Some(&SectionRef::Output(2)));
        evaluator.data = data;
        // The result is observed through its last use. Dynamic error
        // destruction is outside the arithmetic contract.
        let result = std::mem::ManuallyDrop::new(evaluator.binary(
            if add { BinOp::Add } else { BinOp::Sub },
            Val { value: a, base: base(i) },
            Val { value: b, base: base(j) },
        ));
        assert!(result.is_err() == (expected == E));
        match &*result {
            Err(error) => {
                // Compare the full diagnostic in native words so memcmp's
                // byte loop does not force a 53-step bound on every loop.
                let message = b"at least one side of the expression must be absolute";
                let (words, tail) = error.message().as_bytes().as_chunks::<16>();
                let (expected_words, expected_tail) = message.as_chunks::<16>();
                assert!(words.len() == 3);
                for i in 0..3 {
                    assert!(u128::from_ne_bytes(words[i]) == u128::from_ne_bytes(expected_words[i]));
                }
                let tail_word = |bytes: &[u8]| u32::from_ne_bytes(bytes.try_into().unwrap());
                assert!(tail_word(tail) == tail_word(expected_tail));
            }
            Ok(val) => {
                assert!(val.base == base(expected));
                // GNU relocates both offsets when sections differ. LLD uses
                // virtual addresses directly and maps address-1 to the end.
                let adjust = |k: usize| if !lld && i >= X && j >= X && i != j { [0, 0, 0x100, 0x200][k] } else { 0 };
                let left = a.wrapping_add(adjust(i));
                let right = b.wrapping_add(adjust(j));
                let value = if add { left.wrapping_add(right) } else { left.wrapping_sub(right) };
                let value = match (lld, expected, value) {
                    (true, X, 0xff) => 0x107,
                    (true, Y, 0x1ff) => 0x209,
                    _ => value,
                };
                assert!(val.value == value);
                kani::cover!(add && a == u64::MAX && b == 1 && val.value == 0, "wrap at word end");
                kani::cover!(!lld && !add && i == X && j == Y && a == b, "GNU distinct sections");
                kani::cover!(!add && i == Y && j == Y && val.value == 0, "same section cancellation");
            }
        }
        kani::cover!(expected == E && i != j, "LLD diagnostic");
        kani::cover!(data && lld && add && i == X && j == Y, "LLD DATA keeps left section");
    }
}
