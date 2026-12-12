//! Bounded graph specification. Assign each stable identity one bit and drop
//! absent vertices from roots and adjacency before comparing generations.
#[derive(Clone, Copy)]
struct Graph {
    present: u8,
    roots: u8,
    edges: [u8; 3],
}

impl Graph {
    fn new(present: u8, roots: u8, mut edges: [u8; 3]) -> Self {
        let present = present & 7;
        for (i, row) in edges.iter_mut().enumerate() {
            *row &= if present & (1 << i) != 0 { present } else { 0 };
        }
        Self { present, roots: roots & present, edges }
    }
}

fn closure(mut live: u8, edges: [u8; 3]) -> u8 {
    // A simple path through three vertices has at most two edges.
    for _ in 0..2 {
        let prior = live;
        for (i, row) in edges.iter().enumerate() {
            if prior & (1 << i) != 0 {
                live |= row;
            }
        }
    }
    live
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn union_cone_preserves_reachability() {
    let old = Graph::new(kani::any(), kani::any(), kani::any());
    let new = Graph::new(kani::any(), kani::any(), kani::any());
    let mut changed = (old.present ^ new.present) | (old.roots ^ new.roots);
    for i in 0..3 {
        if old.edges[i] != new.edges[i] {
            changed |= 1 << i;
        }
    }
    let union = std::array::from_fn(|i| old.edges[i] | new.edges[i]);
    let dirty = closure(changed, union);
    let saved = closure(old.roots, old.edges);
    let reused = saved & new.present & !dirty;
    // Seed with surviving roots and reused live nodes. Only edges into the
    // dirty cone may add live nodes during the incremental traversal.
    let actual = closure(new.roots | reused, new.edges.map(|row| row & dirty));
    assert_eq!(actual, closure(new.roots, new.edges));
}

#[cfg(test)]
mod enumeration;

#[cfg(kani)]
mod indexed {
    include!("../tests/kani/indexed.rs");
}
