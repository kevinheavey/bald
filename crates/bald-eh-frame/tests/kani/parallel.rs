mod parallel_proofs {
    use super::{CieIndex, EhFrameFragmentId, Frag, FragKind, InputSectionId, Rec, RecKind, cie_fragment};
    use ::std::sync::atomic::{AtomicBool, Ordering};
    // A successful collection must consume this permission exactly once.
    // Reject an early set_len even if the caller subsequently returns Err.
    static MAY_PUBLISH: AtomicBool = AtomicBool::new(false);
    #[derive(Default)]
    struct FragmentBuffer(::std::vec::Vec<Frag>);
    impl FragmentBuffer {
        fn with_capacity(capacity: usize) -> Self {
            assert!(capacity == 3);
            Self(::std::vec::Vec::with_capacity(capacity))
        }
        fn spare_capacity_mut(&mut self) -> &mut [::std::mem::MaybeUninit<Frag>] {
            self.0.spare_capacity_mut()
        }
        unsafe fn set_len(&mut self, len: usize) {
            assert!(MAY_PUBLISH.swap(false, Ordering::Relaxed));
            assert!(len == 3);
            // SAFETY: forward the caller's initialization and capacity contract.
            unsafe { self.0.set_len(len) };
        }
    }
    impl ::std::ops::Deref for FragmentBuffer {
        type Target = [Frag];
        fn deref(&self) -> &[Frag] {
            &self.0
        }
    }

    // Model indexed collection by its ordered result, deduplication by key
    // equality, and errors by their return path. Keep the fragment writer,
    // section plans, uninitialized allocation and publication unchanged.
    mod bald_par {
        pub(crate) struct Par;
        impl Par {
            pub(super) fn iter<'a, T>(&self, v: &'a super::Vec<T>) -> ::std::slice::Iter<'a, T> {
                v.pair().iter()
            }
            pub(super) fn chunks<'a, T>(&self, v: &'a super::Vec<T>, n: usize) -> ::std::iter::Once<&'a [T]> {
                assert!(n >= 2);
                ::std::iter::once(&v.pair()[..])
            }
            pub(super) fn into_iter<T>(&self, v: super::Vec<T>) -> ::std::array::IntoIter<T, 2> {
                let super::Vec::Two(rows) = v else { panic!("two fragment slots") };
                rows.into_iter()
            }
        }
    }
    mod rayon {
        pub fn current_num_threads() -> usize {
            1
        }
    }
    type CieKey<'a> = &'a u8;
    // The two sections share one CIE identity. Enforce that projection
    // on each lookup, insertion and construction of a canonical owner.
    struct FxHashMap<K, V>(Option<(K, V)>);
    impl<K, V> Default for FxHashMap<K, V> {
        fn default() -> Self {
            Self(None)
        }
    }
    struct Entry<'m, K, V>(&'m mut Option<(K, V)>, K);
    impl<K, V> Entry<'_, K, V> {
        fn or_insert(self, value: V) {
            self.0.get_or_insert((self.1, value));
        }
    }
    impl<'a, 'b, V> FxHashMap<&'a CieKey<'b>, V> {
        fn entry(&mut self, key: &'a CieKey<'b>) -> Entry<'_, &'a CieKey<'b>, V> {
            assert!(**key == 0);
            Entry(&mut self.0, key)
        }
        fn iter(&self) -> impl Iterator<Item = (&&'a CieKey<'b>, &V)> {
            self.0.iter().map(|(k, v)| (k, v))
        }
    }
    impl<V> ::std::ops::Index<&CieKey<'_>> for FxHashMap<&CieKey<'_>, V> {
        type Output = V;
        fn index(&self, k: &CieKey<'_>) -> &V {
            assert!(**k == 0);
            &self.0.as_ref().unwrap().1
        }
    }
    impl<K, V> IntoIterator for FxHashMap<K, V> {
        type Item = (K, V);
        type IntoIter = ::std::option::IntoIter<(K, V)>;
        fn into_iter(self) -> Self::IntoIter {
            self.0.into_iter()
        }
    }
    impl<'a, 'b, V> FromIterator<(&'a CieKey<'b>, V)> for FxHashMap<&'a CieKey<'b>, V> {
        fn from_iter<I: IntoIterator<Item = (&'a CieKey<'b>, V)>>(rows: I) -> Self {
            let mut result = Self::default();
            for (key, v) in rows {
                assert!(**key == 0);
                result.0 = Some((key, v));
            }
            result
        }
    }
    // Unique ownership suffices to inspect the published vector. The
    // caller's reference counting uses atomic fences outside this check.
    mod std {
        pub mod sync {
            #[derive(Default)]
            pub struct Arc<T>(T);
            impl<T> Arc<T> {
                pub fn new(value: T) -> Self {
                    Self(value)
                }
            }
            impl<T> ::std::ops::Deref for Arc<T> {
                type Target = T;
                fn deref(&self) -> &Self::Target {
                    &self.0
                }
            }
        }
    }
    #[derive(Default)]
    struct EhFrames {
        frags: std::sync::Arc<FragmentBuffer>,
        size: u64,
        fde_count: usize,
        plan: Option<Plan>,
    }
    type Result<T> = ::std::result::Result<T, ()>;
    fn missing(_: &str) {}
    fn literal(_: &str) {}
    fn missing_message(_: ()) {}
    macro_rules! format {
        ($($t:tt)*) => {
            ()
        };
    }
    macro_rules! with_plan {
        ($sections:expr, $plan:expr, $write:expr) => {{
            assert!($sections.len() == 2);
            Ok(EhFrames { plan: Some($plan), ..EhFrames::default() })
        }};
    }
    include!("../../src/collect_parallel.rs");

    // Each temporary list has at most one entry per section or record.
    // Keep these lists inline while the final fragment buffer uses the
    // real allocator, spare slices and publication boundary.
    enum Vec<T> {
        Empty,
        One([T; 1]),
        Two([T; 2]),
    }
    // The three filtered record scans all see one leading CIE followed
    // by one FDE. Evaluate the real predicate at both positions before
    // exposing the checked singleton, without a nested iterator loop.
    struct Pair<'a, T>(&'a [T; 2]);
    impl<'a, T> Pair<'a, T> {
        fn filter(self, mut predicate: impl FnMut(&&'a T) -> bool) -> ::std::option::IntoIter<&'a T> {
            let [first, second] = self.0;
            assert!(predicate(&first) && !predicate(&second));
            Some(first).into_iter()
        }
        fn zip<U: IntoIterator>(self, other: U) -> ::std::iter::Zip<::std::slice::Iter<'a, T>, U::IntoIter> {
            self.0.iter().zip(other)
        }
    }
    impl<T> Vec<T> {
        // Loops over borrowed planning vectors visit both records or
        // both sections. Other lengths are still allowed for CIE lists.
        fn pair(&self) -> &[T; 2] {
            let Self::Two(rows) = self else { panic!("expected a pair") };
            rows
        }
        fn iter(&self) -> Pair<'_, T> {
            Pair(self.pair())
        }
        fn new() -> Self {
            Self::Empty
        }
        fn with_capacity(cap: usize) -> Self {
            assert!(cap <= 2);
            Self::new()
        }
        fn push(&mut self, item: T) {
            *self = match ::std::mem::replace(self, Self::Empty) {
                Self::Empty => Self::One([item]),
                Self::One([a]) => Self::Two([a, item]),
                Self::Two(_) => panic!("third planning item"),
            };
        }
    }
    impl<T> ::std::ops::Deref for Vec<T> {
        type Target = [T];
        fn deref(&self) -> &[T] {
            match self {
                Self::Empty => &[],
                Self::One(a) => a,
                Self::Two(a) => a,
            }
        }
    }
    impl<T> IntoIterator for Vec<T> {
        type Item = T;
        type IntoIter = ::std::iter::Chain<::std::option::IntoIter<T>, ::std::option::IntoIter<T>>;
        fn into_iter(self) -> Self::IntoIter {
            let [first, second] = match self {
                Self::Empty => [None, None],
                Self::One([a]) => [Some(a), None],
                Self::Two([a, b]) => [Some(a), Some(b)],
            };
            first.into_iter().chain(second)
        }
    }
    impl<'a, T> IntoIterator for &'a Vec<T> {
        type Item = &'a T;
        type IntoIter = ::std::slice::Iter<'a, T>;
        fn into_iter(self) -> Self::IntoIter {
            self.pair().iter()
        }
    }
    impl<T> FromIterator<T> for Vec<T> {
        fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
            let mut it = items.into_iter();
            let Some(a) = it.next() else { return Self::Empty };
            let Some(b) = it.next() else { return Self::One([a]) };
            assert!(it.next().is_none());
            Self::Two([a, b])
        }
    }

    type Parsed<'a> = Vec<(Vec<Rec>, Vec<CieKey<'a>>)>;
    type Plan = (Vec<SectionPlan>, usize, u64, usize);
    fn records(key: &u8, n: u32, malformed: bool) -> Parsed<'_> {
        let cie = || Rec { in_off: 0, len: 12, kind: RecKind::Cie, payload: CieIndex(0), pc_enc: 0 };
        let fde = |len, owner| Rec { in_off: 12, len, kind: RecKind::Fde, payload: CieIndex(owner), pc_enc: 3 };
        Vec::Two([
            (Vec::Two([cie(), fde(n, 0)]), Vec::One([key])),
            (Vec::Two([cie(), fde(20, u32::from(malformed))]), Vec::One([key])),
        ])
    }
    // Use exactly the same plan on the two sides of the proof. Every
    // field the writer consumes is checked against this value below.
    fn serial_plan(n: u32) -> Plan {
        let owner = EhFrameFragmentId::try_from_usize(0).unwrap();
        let second = u64::from(n) + 12;
        let first = SectionPlan { first: 0, out_off: 0, len: 2, cies: Vec::One([(owner, true)]) };
        let last = SectionPlan { first: 2, out_off: second, len: 1, cies: Vec::One([(owner, false)]) };
        (Vec::Two([first, last]), 3, second + 20, 2)
    }
    #[kani::proof]
    #[kani::unwind(3)]
    fn every_planned_slice_matches_the_serial_prefix() {
        let malformed: bool = kani::any();
        let n = 16 + u32::from(kani::any::<u8>());
        let sections = [InputSectionId::from_usize_unchecked(0, 1), InputSectionId::from_usize_unchecked(1, 1)];
        let (plans, count, size, fdes) =
            collect_parallel(&bald_par::Par, &sections, records(&0, n, malformed)).unwrap().plan.unwrap();
        let (expected, slots, bytes, owners) = serial_plan(n);
        assert!(count == slots && size == bytes && fdes == owners);
        let check = |p: &SectionPlan, cold: &SectionPlan| {
            assert!(p.first == cold.first && p.len == cold.len);
            assert!(p.out_off == cold.out_off);
            assert!(p.cies.len() == 1 && p.cies[0] == cold.cies[0]);
        };
        assert!(plans.len() == 2);
        check(&plans[0], &expected[0]);
        check(&plans[1], &expected[1]);
        kani::cover!(malformed && n == 16, "bad owner still has a counted slot");
        kani::cover!(!malformed && n == 271, "duplicate CIE consumes no bytes");
    }
    fn emit(
        par: &bald_par::Par,
        sections: &[InputSectionId],
        parsed: Parsed<'_>,
        (plans, frag_count, size, fde_count): Plan,
    ) -> Result<EhFrames> {
        include!("../../src/emit.rs")
    }
    #[kani::proof]
    #[kani::unwind(3)]
    fn section_plans_publish_exactly_the_serial_fragments() {
        let malformed: bool = kani::any();
        let n = 16 + u32::from(kani::any::<u8>());
        let sections = [InputSectionId::from_usize_unchecked(0, 1), InputSectionId::from_usize_unchecked(1, 1)];
        MAY_PUBLISH.store(!malformed, Ordering::Relaxed);
        let result = emit(&bald_par::Par, &sections, records(&0, n, malformed), serial_plan(n));
        assert!(result.is_err() == malformed);
        assert!(!MAY_PUBLISH.load(Ordering::Relaxed));
        if let Ok(output) = result {
            assert!(output.frags.len() == 3);
            assert!(output.fde_count == 2);
            let [a, b, c] = &output.frags[..] else { panic!("three fragments") };
            assert!(a.section == sections[0] && a.in_off == 0 && a.len == 12 && a.out_off == 0);
            assert!(matches!(a.kind, FragKind::Cie { relative_at: 0 }));
            assert!(b.section == sections[0] && b.in_off == 12 && b.len == n && b.out_off == 12);
            assert!(c.section == sections[1] && c.in_off == 12 && c.len == 20 && c.out_off == 12 + u64::from(n));
            assert!(matches!(b.kind, FragKind::Fde { cie, pc_enc: 3 } if cie.index() == 0));
            assert!(matches!(c.kind, FragKind::Fde { cie, pc_enc: 3 } if cie.index() == 0));
            assert!(output.size == 12 + u64::from(n) + 20 + 4);
        }
        kani::cover!(!malformed && n == 271, "second CIE filtered");
        kani::cover!(malformed && n == 16, "last FDE fails after deduplication");
    }
}
