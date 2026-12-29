//! Parallel native reachability. Exceptional edges leave the ordered walk intact.
use crate::reachable::Reachable;

use crate::definitions::Definitions;
use crate::object::Object;
use crate::values::FrozenResolution;
use crate::worker::{Shared, seed, work};
use bald_wasm_binary::Ref;
use std::{
    collections::BTreeSet,
    sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
};

struct Marks {
    rows: Vec<(usize, usize)>,
    bits: Vec<AtomicU64>,
}
impl Marks {
    fn new(lengths: impl IntoIterator<Item = usize>) -> Self {
        let mut rows = Vec::new();
        let mut bits = Vec::new();
        for len in lengths {
            rows.push((bits.len(), len));
            bits.extend((0..len.div_ceil(64)).map(|_| AtomicU64::new(0)));
        }
        Self { rows, bits }
    }
    #[inline]
    fn mark(&self, (object, item): Ref) -> bool {
        let (base, len) = self.rows[object];
        assert!(item < len);
        let word = &self.bits[base + item / 64];
        let bit = 1u64 << (item % 64);
        word.load(Ordering::Relaxed) & bit == 0 && word.fetch_or(bit, Ordering::Relaxed) & bit == 0
    }
    fn each(&self, mut visit: impl FnMut(Ref)) {
        for (object, &(base, len)) in self.rows.iter().enumerate() {
            for (offset, word) in self.bits[base..base + len.div_ceil(64)].iter().enumerate() {
                let mut word = word.load(Ordering::Relaxed);
                while word != 0 {
                    visit((object, offset * 64 + word.trailing_zeros() as usize));
                    word &= word - 1;
                }
            }
        }
    }
    fn freeze(self) -> Reachable {
        Reachable::from_bits(self.rows, self.bits.into_iter().map(AtomicU64::into_inner).collect())
    }
}
struct Graph<'a, 'input> {
    objects: &'a [Object<'input>],
    defs: &'a Definitions<'input>,
    cache: &'a FrozenResolution,
    symbols: Marks,
    code: Marks,
    data: Marks,
    globals: Marks,
    tags: Marks,
    failed: AtomicBool,
    jobs: AtomicUsize,
    job_limit: usize,
}
// A bounded number of live tasks can split small frontiers across workers,
// while long narrow chains stay in their current task without per-edge spawns.
struct Job<'a>(&'a AtomicUsize);
impl Drop for Job<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}
struct Worker<'par, 'sc, 'input> {
    graph: &'sc Graph<'sc, 'input>,
    scope: bald_par::Scope<'par, 'sc>,
}
impl<'sc, 'input: 'sc> Shared for Worker<'_, 'sc, 'input> {
    #[inline]
    fn resolve(&self, r: Ref) -> Ref {
        self.graph.cache.resolve(r, || crate::link::resolve(self.graph.objects, self.graph.defs, r))
    }
    #[inline]
    fn symbol(&mut self, r: Ref) -> bool {
        self.graph.symbols.mark(r)
    }
    #[inline]
    fn code(&mut self, r: Ref) -> bool {
        self.graph.code.mark(r)
    }
    #[inline]
    fn data(&mut self, r: Ref) -> bool {
        self.graph.data.mark(r)
    }
    #[inline]
    fn global(&mut self, r: Ref) -> bool {
        self.graph.globals.mark(r)
    }
    #[inline]
    fn tag(&mut self, r: Ref) -> bool {
        self.graph.tags.mark(r)
    }
    #[inline]
    fn failed(&self) -> bool {
        self.graph.failed.load(Ordering::Relaxed)
    }
    #[inline]
    fn split(&mut self) -> bool {
        let graph = self.graph;
        loop {
            let jobs = graph.jobs.load(Ordering::Relaxed);
            if jobs >= graph.job_limit {
                return false;
            }
            if graph.jobs.compare_exchange(jobs, jobs + 1, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                return true;
            }
        }
    }
    #[inline]
    fn spawn(&mut self, batch: Vec<Ref>) {
        let graph = self.graph;
        self.scope.spawn(move |_, scope| job(Worker { graph, scope }, batch));
    }
}
fn job(mut worker: Worker<'_, '_, '_>, batch: Vec<Ref>) {
    let graph = worker.graph;
    let _job = Job(&graph.jobs);
    if !work(&mut worker, graph.objects, batch) {
        graph.failed.store(true, Ordering::Relaxed);
    }
}

#[expect(clippy::too_many_arguments)]
pub fn mark(
    par: &bald_par::Par,
    objects: &[Object<'_>],
    defs: &Definitions<'_>,
    cache: &FrozenResolution,
    seeds: &[Ref],
    pool: &rayon::ThreadPool,
    symbols: &mut Reachable,
    code: &mut Reachable,
    data: &mut Reachable,
    globals: &mut BTreeSet<Ref>,
    tags: &mut BTreeSet<Ref>,
) -> bool {
    let graph = Graph {
        objects,
        defs,
        cache,
        symbols: Marks::new(objects.iter().map(|o| o.symbols.len())),
        code: Marks::new(objects.iter().map(|o| o.code.len())),
        data: Marks::new(objects.iter().map(|o| o.data.len())),
        globals: Marks::new(objects.iter().map(|o| o.defined_globals.len())),
        tags: Marks::new(objects.iter().map(|o| o.tags.len())),
        failed: AtomicBool::new(false),
        jobs: AtomicUsize::new(0),
        job_limit: pool.current_num_threads().saturating_mul(2),
    };
    for r in symbols.iter() {
        graph.symbols.mark(r);
    }
    for r in code.iter() {
        graph.code.mark(r);
    }
    for r in data.iter() {
        graph.data.mark(r);
    }
    for &r in globals.iter() {
        graph.globals.mark(r);
    }
    for &r in tags.iter() {
        graph.tags.mark(r);
    }
    par.install_in(pool, |par| {
        par.scope(|_, scope| {
            let mut worker = Worker { graph: &graph, scope };
            let pending = seed(&mut worker, objects, seeds);
            let batch_size = pending.len().div_ceil(graph.job_limit).max(1);
            graph.jobs.store(pending.len().div_ceil(batch_size), Ordering::Relaxed);
            for batch in pending.chunks(batch_size) {
                worker.spawn(batch.to_vec());
            }
        })
    });
    debug_assert_eq!(graph.jobs.load(Ordering::Relaxed), 0);
    if graph.failed.load(Ordering::Relaxed) {
        return false;
    }
    *symbols = graph.symbols.freeze();
    *code = graph.code.freeze();
    *data = graph.data.freeze();
    graph.globals.each(|r| {
        globals.insert(r);
    });
    graph.tags.each(|r| {
        tags.insert(r);
    });
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{object::Comdat, values::ResolutionCache};
    use bald_wasm_binary::binary::{blob, name, section, uint};

    fn fixture(edges: &[Vec<usize>]) -> Vec<u8> {
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        let mut data = Vec::new();
        uint(&mut data, edges.len() as u32);
        let mut starts = Vec::new();
        for edges in edges {
            data.extend([0, 0x41, 0, 0x0b]);
            uint(&mut data, edges.len() as u32 * 4);
            starts.push(data.len());
            data.resize(data.len() + edges.len() * 4, 0);
        }
        section(&mut bytes, 11, &data);
        let mut symbols = Vec::new();
        uint(&mut symbols, edges.len() as u32);
        for (index, edges) in edges.iter().enumerate() {
            symbols.extend([1, 2]); // Local data definitions.
            name(&mut symbols, &format!("node-{index}"));
            uint(&mut symbols, index as u32);
            uint(&mut symbols, 0);
            uint(&mut symbols, edges.len() as u32 * 4);
        }
        let mut linking = Vec::new();
        name(&mut linking, "linking");
        linking.extend([2, 8]);
        blob(&mut linking, &symbols);
        section(&mut bytes, 0, &linking);
        let mut relocs = Vec::new();
        name(&mut relocs, "reloc.DATA");
        uint(&mut relocs, 0);
        uint(&mut relocs, edges.iter().map(Vec::len).sum::<usize>() as u32);
        for (index, edges) in edges.iter().enumerate() {
            for (offset, &target) in edges.iter().enumerate() {
                relocs.push(5); // R_WASM_MEMORY_ADDR_I32
                uint(&mut relocs, (starts[index] + offset * 4) as u32);
                uint(&mut relocs, target as u32);
                uint(&mut relocs, 0);
            }
        }
        section(&mut bytes, 0, &relocs);
        bytes
    }

    #[test]
    fn literal_leaves_keep_reachability_and_discarded_fallback() {
        let edges = vec![vec![1, 2], vec![3], vec![], vec![], vec![]];
        let bytes = fixture(&edges);
        let mut objects = vec![crate::parse::parse("leaves.o".into(), &bytes).unwrap()];
        objects[0].data_names.fill("bucket");
        let cache = ResolutionCache::new([5]);
        for i in 0..5 {
            cache.set((0, i), (0, i));
        }
        let frozen = cache.freeze();
        let defs = Definitions::new();
        for threads in [1, 2, 8] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            // Section names never keep a segment alive.
            let mut symbols = Reachable::new([5], true);
            let mut code = Reachable::new([0], true);
            let mut data = Reachable::new([5], true);
            assert!(bald_test_support_par::par(|par| mark(
                par,
                &objects,
                &defs,
                &frozen,
                &[(0, 0), (0, 2), (0, 0)],
                &pool,
                &mut symbols,
                &mut code,
                &mut data,
                &mut BTreeSet::new(),
                &mut BTreeSet::new()
            )));
            assert_eq!(symbols.into_sorted_positions(), (0..4).map(|i| (0, i)).collect::<Vec<_>>());
            assert_eq!(data.into_sorted_positions(), (0..4).map(|i| (0, i)).collect::<Vec<_>>());
            objects[0].comdats.push(Comdat { name: "discarded", entries: vec![], discarded: true });
            objects[0].data[2].discarded = true;
            let mut symbols = Reachable::new([5], true);
            let mut code = Reachable::new([0], true);
            let mut data = Reachable::new([5], true);
            data.insert((0, 4));
            assert!(!bald_test_support_par::par(|par| mark(
                par,
                &objects,
                &defs,
                &frozen,
                &[(0, 0)],
                &pool,
                &mut symbols,
                &mut code,
                &mut data,
                &mut BTreeSet::new(),
                &mut BTreeSet::new()
            )));
            assert!(symbols.into_sorted_positions().is_empty());
            assert_eq!(data.into_sorted_positions(), [(0, 4)]);
            objects[0].data[2].discarded = false;
            objects[0].comdats.clear();
        }
    }

    #[test]
    fn work_stealing_keeps_cycles_dead_subgraphs_and_error_fallback() {
        let edges: Vec<Vec<usize>> = (0..4096)
            .map(|i| {
                let base = i / 2048 * 2048;
                vec![base + (i + 1) % 2048, base + (i * 17 + 13) % 2048, base + (i * 3 + 7) % 2048]
            })
            .collect();
        let bytes = fixture(&edges);
        let mut objects = vec![crate::parse::parse("graph.o".into(), &bytes).unwrap()];
        let cache = ResolutionCache::new([edges.len()]);
        for i in 0..edges.len() {
            cache.set((0, i), (0, i));
        }
        let frozen = cache.freeze();
        let defs = Definitions::new();
        for threads in [1, 2, 8] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            for seeds in [vec![], vec![(0, 0)], vec![(0, 0), (0, 2048), (0, 0)]] {
                let mut expected = BTreeSet::new();
                let mut pending = seeds.clone();
                while let Some(r) = pending.pop() {
                    if expected.insert(r) {
                        pending.extend(edges[r.1].iter().map(|&i| (0, i)));
                    }
                }
                let mut symbols = Reachable::new([edges.len()], true);
                let mut code = Reachable::new([0], true);
                let mut data = Reachable::new([edges.len()], true);
                let mut globals = BTreeSet::new();
                let mut tags = BTreeSet::new();
                assert!(bald_test_support_par::par(|par| mark(
                    par,
                    &objects,
                    &defs,
                    &frozen,
                    &seeds,
                    &pool,
                    &mut symbols,
                    &mut code,
                    &mut data,
                    &mut globals,
                    &mut tags
                )));
                assert_eq!(symbols.iter().collect::<BTreeSet<_>>(), expected);
                assert_eq!(data.iter().collect::<BTreeSet<_>>(), expected);
                assert_eq!(code.iter().count(), 0);
                assert!(globals.is_empty() && tags.is_empty());
            }
            objects[0].comdats.push(Comdat { name: "discarded", entries: vec![], discarded: true });
            objects[0].data[35].discarded = true;
            let mut symbols = Reachable::new([edges.len()], true);
            let mut code = Reachable::new([0], true);
            let mut data = Reachable::new([edges.len()], true);
            data.insert((0, 4095));
            assert!(!bald_test_support_par::par(|par| mark(
                par,
                &objects,
                &defs,
                &frozen,
                &[(0, 0), (0, 35)],
                &pool,
                &mut symbols,
                &mut code,
                &mut data,
                &mut BTreeSet::new(),
                &mut BTreeSet::new()
            )));
            assert_eq!(symbols.iter().count(), 0);
            assert_eq!(data.iter().collect::<Vec<_>>(), [(0, 4095)]);
            objects[0].data[35].discarded = false;
            objects[0].comdats.clear();
        }
        // Temporary freezing preserves both unvisited and cached coordinates.
        let cache = frozen.thaw();
        assert_eq!(cache.resolve((0, 100), || panic!("lost prefill")), (0, 100));
    }
}
