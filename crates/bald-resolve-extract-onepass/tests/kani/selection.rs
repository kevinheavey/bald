// The handoff is a pair of unique lazy providers, one optional earlier
// definition, and at most one strong root. Shared across the harnesses.
fn prepared_map(earlier: bool) -> Map {
    let mut table = hashbrown::HashTable::with_capacity(2);
    let mut entries = Vec::new();
    for i in 0..2u32 {
        let confirm = u64::from(i + 1);
        table.insert_unique(confirm, i, |_| confirm);
        entries.push(Entry {
            confirm,
            len: 1,
            first: i + 1,
            object: AtomicU32::new(if i == 1 && earlier { 0 } else { NONE }),
            shared: AtomicU32::new(NONE),
            local_ref: AtomicBool::new(false),
            definers: NONE,
            bucket: 0,
        });
    }
    let mut buckets = Vec::new();
    buckets.push(Bucket { table, entries, definers: Vec::new() });
    Map { buckets }
}
fn prepared_roots(map: &Map, strong: bool) -> Vec<Reference<'_>> {
    let mut roots = Vec::new();
    if strong {
        let name = Name { entry: &map.buckets[0].entries[0], definers: &[] };
        roots.push(Reference { name, at: 1, local: false });
    }
    roots
}
fn prepared_member<'link, T: ExtractionInput<'link>>(
    files: &[T],
    index: usize,
) -> Option<(LazyRows<'link>, &'link [GsymMeta])> {
    if index == 0 {
        return None;
    }
    let ExtractionView::Summary { syms, meta, .. } = files[index].extraction_view() else { unreachable!() };
    Some((syms, meta))
}

// The planner folds over the three input sizes for its optional parse
// pipeline. Visit each file in order without raising the loop bound
// for every nested demand/edge walk in plan.rs.
struct Inputs<'a, T>(&'a [T]);
impl<T> std::ops::Deref for Inputs<'_, T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.0
    }
}
impl<T> Inputs<'_, T> {
    fn iter(&self) -> &Self {
        self
    }
    fn fold<U>(&self, start: U, mut f: impl FnMut(U, &T) -> U) -> U {
        assert!(self.len() == 3);
        let first = f(start, &self[0]);
        let second = f(first, &self[1]);
        f(second, &self[2])
    }
}

// The cached reference records the identity of Y and its locality.
// Neither the consumer nor the final provider refers to a lazy name.
fn prepared_refs(index: usize, dependency: bool) -> &'static [Ref] {
    const Y: &[Ref] = &[Ref(2, false)];
    assert!(index < 3);
    if dependency && index == 1 { Y } else { &[] }
}

fn schedule<'link>(
    files: &[ExtractionView<'_, 'link>],
    strong: bool,
    earlier: bool,
    dependency: bool,
) -> Option<Selection> {
    let par = &Par;
    let storage = &bald_input_storage::LinkStorage;
    let (pre, on_parsed): Parse<'_, 'link> = (None, None);
    let end = files.len();
    let map = prepared_map(earlier);
    let roots_list = prepared_roots(&map, strong);
    let member = |i| prepared_member(files, i);
    let files = &Inputs(files);
    // Use the cache result proved separately below. The rows and
    // table are immutable, and each cache slot has its own OnceCell.
    macro_rules! include {
        ("refs.rs") => {
            core::include!("../tests/kani/cached.rs")
        };
    }
    core::include!("../../src/plan.rs")
}

// One eager object then two lazy providers, one per archive. X is
// strongly or weakly demanded. Y is defined already or weakly demanded.
// The first member defines X and refers to Y (weakly or strongly).
// The second defines Y. Each name has one lazy provider.
fn scenario(check: impl FnOnce(&[ExtractionView<'_, '_>], bool, bool, bool)) {
    use bald_elf_types::{STB_GLOBAL, STB_WEAK};
    let (strong, earlier, dependency): (bool, bool, bool) = kani::any();
    let symbols = [
        Symbol { st_other: 0, undefined: true, binding: if strong { STB_GLOBAL } else { STB_WEAK } },
        Symbol { st_other: 0, undefined: !earlier, binding: if earlier { STB_GLOBAL } else { STB_WEAK } },
    ];
    let meta = |c| GsymMeta { h: 0, c, len: 1, flags: 0 };
    let metadata = [meta(1), meta(2)];
    let obj = Object { symbols: &symbols, first_global: 0, meta: &metadata, versioned_globals: false };
    let a = [LazySym::Def(b"x"), if dependency { LazySym::StrongUndef(b"y") } else { LazySym::WeakUndef(b"y") }];
    let b = [LazySym::Def(b"y")];
    let member = |rows, meta| ExtractionView::Summary { name: "", data: &[], syms: LazyRows(rows), meta, lazy: true };
    let files = [ExtractionView::Object(&obj), member(&a, &metadata), member(&b, &metadata[1..])];
    check(&files, strong, earlier, dependency);
}

#[kani::proof]
#[kani::unwind(4)]
fn definitions_and_roots_reach_the_planner() {
    scenario(|files, _, _, _| {
        let roots = Roots { undefined: &[], forced: &[] };
        let _ = decide(&Par, &bald_input_storage::LinkStorage, files, &roots, (None, None));
    });
}

#[kani::proof]
#[kani::unwind(3)]
fn materialized_members_only_pass_strong_references() {
    scenario(|files, _, earlier, dependency| {
        let map = prepared_map(earlier);
        let member = |i| prepared_member(files, i);
        let member_refs: Vec<MemberRefs> = (0..files.len()).map(|_| Once::new()).collect();
        let refs = core::include!("../../src/refs.rs");
        let verify = |i| {
            let actual = refs(i);
            let expected = prepared_refs(i, dependency);
            assert!(actual.len() == expected.len());
            if !expected.is_empty() {
                assert!(actual[0].0 == expected[0].0 && actual[0].1 == expected[0].1);
            }
        };
        verify(0);
        verify(1);
        verify(2);
        verify(1);
        kani::cover!(dependency && !refs(1).is_empty(), "strong Y reference retained");
        kani::cover!(!dependency && refs(1).is_empty(), "weak dependency not retained");
    });
}

#[kani::proof]
#[kani::unwind(3)]
fn accepted_members_follow_serial_demand() {
    scenario(|files, strong, earlier, dependency| {
        let result = schedule(files, strong, earlier, dependency);
        // Scan in input order. A weak undefined symbol cannot open an
        // archive, and a loaded definition remains available at later steps.
        let mut unresolved = [strong, false];
        let mut expected = [0; 2];
        let mut count = 0;
        for i in 0..2 {
            if unresolved[i] {
                expected[count] = i + 1;
                count += 1;
                unresolved[i] = false;
                if i == 0 && dependency && !earlier {
                    unresolved[1] = true;
                }
            }
        }
        if let Some(plan) = result {
            assert!(plan.live.len() == 3 && plan.live[0]);
            for i in 1..3 {
                assert!(plan.live[i] == expected[..count].contains(&i));
            }
            assert!(plan.order.len() == count);
            for i in 0..count {
                assert!(plan.order[i] == expected[i]);
            }
            assert!(plan.load_at.is_empty() && plan.load_order.is_none());
            assert!(
                plan.script_undefined.is_none() && plan.script_provided.is_none() && plan.script_definitions.is_empty()
            );
            kani::cover!(strong && !earlier && dependency && plan.order.len() == 2, "later dependency");
            kani::cover!(
                strong && earlier && dependency && plan.order.len() == 1,
                "earlier definition satisfies dependency"
            );
            kani::cover!(!strong && !earlier && plan.order.is_empty(), "weak references alone");
            kani::cover!(strong && !earlier && !dependency && plan.order.len() == 1, "weak dependency does not load Y");
        }
    });
}

fn check_root(actual: Reference<'_>, expected: Reference<'_>) {
    assert!(actual.at == expected.at && actual.local == expected.local);
    assert!(std::ptr::eq(actual.name.entry, expected.name.entry));
    assert!(actual.name.definers.is_empty());
}
