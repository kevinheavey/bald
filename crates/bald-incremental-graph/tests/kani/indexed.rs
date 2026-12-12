// Four fixed, distinct identities. Projection to one byte preserves all
// comparisons and index lookups. The bounded maps only supply storage. The
// update still computes differences, walks both adjacency lists, seeds the
// dirty cone and decides reuse.
type Id = u8;
include!("storage.rs");
#[derive(Clone, Copy, Default)]
struct Node {
    id: Id,
    edges: Vec<Id>,
    root: bool,
    live: bool,
}

struct FxHashSet<K>([bool; 4], std::marker::PhantomData<K>);
impl Default for FxHashSet<Id> {
    fn default() -> Self {
        Self([false; 4], std::marker::PhantomData)
    }
}
impl FxHashSet<Id> {
    fn insert(&mut self, id: Id) -> bool {
        !std::mem::replace(&mut self.0[id as usize], true)
    }
    fn contains(&self, id: &Id) -> bool {
        self.0[*id as usize]
    }
    fn len(&self) -> usize {
        self.0.iter().filter(|x| **x).count()
    }
}
struct FxHashMap<K, V>([Option<V>; 4], std::marker::PhantomData<K>);
impl<V> Default for FxHashMap<Id, V> {
    fn default() -> Self {
        Self([const { None }; 4], std::marker::PhantomData)
    }
}
impl<V> std::iter::FromIterator<(Id, V)> for FxHashMap<Id, V> {
    fn from_iter<I: IntoIterator<Item = (Id, V)>>(items: I) -> Self {
        let mut table = Self::default();
        for (id, value) in items {
            table.0[id as usize] = Some(value);
        }
        table
    }
}
impl<V> FxHashMap<Id, V> {
    fn get(&self, id: &Id) -> Option<&V> {
        self.0[*id as usize].as_ref()
    }
    fn len(&self) -> usize {
        self.0.iter().filter(|slot| slot.is_some()).count()
    }
    fn entry(&mut self, id: Id) -> Slot<'_, V> {
        Slot(&mut self.0[id as usize])
    }
}
impl<V> std::ops::Index<&Id> for FxHashMap<Id, V> {
    type Output = V;
    fn index(&self, id: &Id) -> &V {
        self.get(id).unwrap()
    }
}
struct Slot<'a, V>(&'a mut Option<V>);
impl<'a, V: Default> Slot<'a, V> {
    fn or_default(self) -> &'a mut V {
        self.0.get_or_insert_with(V::default)
    }
}

include!("../../src/update.rs");

fn solve(roots: [bool; 4], edges: [Option<usize>; 4]) -> [bool; 4] {
    let mut live = roots;
    // Three synchronous rounds suffice for any simple path on four vertices.
    for _ in 0..3 {
        let prior = live;
        for i in 0..4 {
            if let Some(target) = edges[i] {
                live[target] |= prior[i];
            }
        }
    }
    live
}

#[kani::proof]
#[kani::unwind(7)]
fn two_indexed_edits_match_fresh_cycle_reachability() {
    let ids: [Id; 4] = [3, 0, 2, 1];
    let table = FxHashSet([true; 4], std::marker::PhantomData);
    let mut roots = [true, kani::any(), kani::any(), false];
    // Delete 0 -> 1, then add 3 -> 2 and make 3 a root. Both cycle
    // vertices independently may have another reason to stay live.
    let old = [Some(1), Some(2), Some(1), None];
    let detached = [None, Some(2), Some(1), None];
    let attached = [None, Some(2), Some(1), Some(2)];
    let live = solve(roots, old);
    let node =
        |i: usize| Node { id: ids[i], edges: Vec::from_iter(old[i].map(|j| ids[j])), root: roots[i], live: live[i] };
    let initial = [node(0), node(1), node(2), node(3)];
    let (first, reused) = update_indexed(&initial, &ids, &detached.map(Vec::from_iter), &roots, &table);
    let cold = solve(roots, detached);
    assert!(first.len() == 4);
    for i in 0..4 {
        assert!(first[i].id == ids[i] && first[i].root == roots[i] && first[i].live == cold[i]);
        assert!(first[i].edges.len() == usize::from(detached[i].is_some()));
        if let Some(j) = detached[i] {
            assert!(first[i].edges[0] == ids[j]);
        }
    }
    assert!(reused == 1);
    roots[3] = true;
    let (second, reused) = update_indexed(&first, &ids, &attached.map(Vec::from_iter), &roots, &table);
    let fresh = solve(roots, attached);
    assert!(second.len() == 4);
    for i in 0..4 {
        assert!(second[i].id == ids[i] && second[i].root == roots[i] && second[i].live == fresh[i]);
        assert!(second[i].edges.len() == usize::from(attached[i].is_some()));
        if let Some(j) = attached[i] {
            assert!(second[i].edges[0] == ids[j]);
        }
    }
    assert!(reused == 1);
    kani::cover!(!first[1].live && second[1].live, "cycle loses its only root and regains a different one");
    kani::cover!(first[1].live && roots[2], "cycle retains an independent root");
    kani::cover!(roots[1] && roots[2], "multiple roots in one cycle");
}
