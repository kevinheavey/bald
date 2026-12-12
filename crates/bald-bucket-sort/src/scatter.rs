struct Plan<B> {
    cursors: Vec<usize>,
    ids: Vec<B>,
}

impl<B: BucketId> Plan<B> {
    fn count<T>(items: &[T], buckets: usize, bucket: impl Fn(&T) -> B) -> Self {
        let mut cursors = vec![0; buckets];
        let ids = items
            .iter()
            .map(|item| {
                let id = bucket(item);
                cursors[id.into()] += 1;
                id
            })
            .collect();
        Self { cursors, ids }
    }
}

/// Counted cursors are private to the prefix pass. Only its result
/// offers the disjoint destinations used by scatter.
struct Positioned<'a, B>(&'a mut [Plan<B>]);

struct PositionedRow<'a, B>(&'a mut Plan<B>);

impl<'a, B: BucketId> Positioned<'a, B> {
    fn rows(self, par: &Par) -> impl IndexedParallelIterator<Item = PositionedRow<'a, B>> {
        par.iter_mut(self.0).map(PositionedRow)
    }
}

impl<'a, B: BucketId> PositionedRow<'a, B> {
    #[inline]
    fn destinations(self) -> impl Iterator<Item = usize> + 'a {
        let plan = self.0;
        plan.ids.iter().map(|&id| {
            let slot = &mut plan.cursors[id.into()];
            let at = *slot;
            *slot += 1;
            at
        })
    }
}

fn scatter<T: Copy + Send + Sync, B: BucketId>(
    par: &Par,
    items: &[T],
    buckets: usize,
    bucket: impl Fn(&T) -> B + Sync,
) -> (std::vec::Vec<T>, Vec<usize>) {
    let n = items.len();
    let chunk = n.div_ceil(rayon::current_num_threads() * 4);
    let mut plans: Vec<_> = par.chunks(items, chunk).map(|part| Plan::count(part, buckets, &bucket)).collect();
    let (starts, positioned) = prefixes(&mut plans, buckets);
    let mut sorted = std::vec::Vec::<T>::with_capacity(n);
    let destination = sorted.as_mut_ptr() as usize;
    par.chunks(items, chunk).zip(positioned.rows(par)).for_each(|(part, row)| {
        for (item, at) in part.iter().zip(row.destinations()) {
            // SAFETY: the prefix sums partition 0..n by bucket and chunk.
            // The saved integer IDs advance each cursor exactly as many
            // times as counted, so no two writes can share a slot.
            unsafe { (destination as *mut T).add(at).write(*item) };
        }
    });
    // SAFETY: each input contributed one ID and one disjoint write.
    unsafe { sorted.set_len(n) };
    (sorted, starts)
}

#[inline(always)]
fn prefixes<B>(plans: &mut [Plan<B>], buckets: usize) -> (Vec<usize>, Positioned<'_, B>) {
    let mut starts = Vec::with_capacity(buckets + 1);
    let mut at = 0;
    for b in 0..buckets {
        starts.push(at);
        for plan in plans.iter_mut() {
            let count = plan.cursors[b];
            plan.cursors[b] = at;
            at += count;
        }
    }
    starts.push(at);
    (starts, Positioned(plans))
}
