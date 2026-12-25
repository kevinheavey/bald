//! Append to a vector from several threads: each region of the new elements
//! is filled by one task, and the vector grows only when all are full.
use bald_par::Par;
use rayon::prelude::*;
use std::mem::MaybeUninit;

/// One task's share of the new elements, filled front to back.
pub struct Region<'a, T> {
    slots: &'a mut [MaybeUninit<T>],
    /// Every slot before this one is initialized.
    len: usize,
}

/// A region whose every element is written. Only [`Region::finish`] makes one.
pub struct Filled<'a, T>(&'a mut [T]);

impl<'a, T> Region<'a, T> {
    /// The next `len` of `rest`'s slots.
    #[inline(always)]
    fn split(rest: &mut &'a mut [MaybeUninit<T>], len: usize) -> Self {
        Self { slots: rest.split_off_mut(..len).expect("the vector has room for every region"), len: 0 }
    }

    /// How many elements are still to be written.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.slots.len() - self.len
    }

    /// # Panics
    ///
    /// If the region is full.
    #[inline(always)]
    pub fn push(&mut self, value: T) {
        self.slots[self.len].write(value);
        self.len += 1;
    }

    /// # Panics
    ///
    /// If `values` yields more than the region has room for.
    #[inline(always)]
    pub fn extend(&mut self, values: impl IntoIterator<Item = T>) {
        let mut values = values.into_iter();
        let mut written = 0;
        for (slot, value) in self.slots[self.len..].iter_mut().zip(values.by_ref()) {
            slot.write(value);
            written += 1;
        }
        self.len += written;
        assert!(self.remaining() != 0 || values.next().is_none(), "too many elements for the region");
    }

    /// # Panics
    ///
    /// If the region has no room for `values`.
    #[inline]
    pub fn extend_from_slice(&mut self, values: &[T])
    where
        T: Copy,
    {
        self.slots[self.len..][..values.len()].write_copy_of_slice(values);
        self.len += values.len();
    }

    /// Append `count` copies of `value`.
    ///
    /// # Panics
    ///
    /// If the region has no room for them.
    #[inline]
    pub fn extend_with(&mut self, count: usize, value: T)
    where
        T: Copy,
    {
        self.slots[self.len..][..count].fill(MaybeUninit::new(value));
        self.len += count;
    }

    /// # Panics
    ///
    /// If any element is unwritten.
    #[inline]
    pub fn finish(self) -> Filled<'a, T> {
        assert_eq!(self.len, self.slots.len(), "a region was not filled");
        // SAFETY: every method above initializes the slots it moves `len` past.
        Filled(unsafe { self.slots.assume_init_mut() })
    }
}

impl<T> std::ops::Deref for Filled<'_, T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.0
    }
}

impl<T> std::ops::DerefMut for Filled<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.0
    }
}

/// The lengths of `[T]::chunks(chunk)` over `total` elements.
pub fn chunk_lens(total: usize, chunk: usize) -> impl Iterator<Item = usize> {
    (0..total.div_ceil(chunk)).map(move |index| chunk.min(total - index * chunk))
}

/// Append regions of `lens` elements to `out`, each written by
/// `fill(index, region)` in parallel. Returns what each call returned beside
/// its region, in order, or the first error. After an error or a panic `out`
/// has its old elements only, and those already written are never dropped.
///
/// A call cannot pass off another call's region as its own:
///
/// ```compile_fail,E0521
/// # use bald_fill_regions::{Filled, append};
/// fn reuse(par: &bald_par::Par, kept: std::sync::Mutex<Option<Filled<'_, u8>>>) {
///     let _ = append(par, &mut Vec::new(), [2], |_, _region| {
///         Ok::<_, ()>((kept.lock().unwrap().take().unwrap(), ()))
///     });
/// }
/// ```
pub fn append<T: Send, R: Send, E: Send>(
    par: &Par,
    out: &mut Vec<T>,
    lens: impl IntoIterator<Item = usize>,
    fill: impl for<'a> Fn(usize, Region<'a, T>) -> Result<(Filled<'a, T>, R), E> + Sync,
) -> Result<Vec<R>, E> {
    let lens: Vec<usize> = lens.into_iter().collect();
    let total = total(lens.iter().copied());
    out.reserve(total);
    let mut rest = out.spare_capacity_mut();
    let regions: Vec<_> = lens.iter().map(|&len| Region::split(&mut rest, len)).collect();
    let results: Vec<Result<R, E>> = (par.into_iter(regions).enumerate())
        .map(|(index, region)| {
            let (_filled, result) = fill(index, region)?;
            Ok(result)
        })
        .collect();
    let results = results.into_iter().collect::<Result<_, E>>()?;
    // SAFETY: the regions partition the `total` slots after the old elements.
    // Each call returned a `Filled` for any lifetime `'a`, which only the region
    // it was given can make, so every region is full.
    unsafe { out.set_len(out.len() + total) };
    Ok(results)
}

/// Fills one region in each of two vectors. A closure does, too. Aeneas needs a trait: it loses what a closure writes to a region.
pub trait FillPair<A, B>: Sync {
    fn fill<'a>(&self, index: usize, first: Region<'a, A>, second: Region<'a, B>) -> (Filled<'a, A>, Filled<'a, B>);
}

impl<A, B, F> FillPair<A, B> for F
where
    F: for<'a> Fn(usize, Region<'a, A>, Region<'a, B>) -> (Filled<'a, A>, Filled<'a, B>) + Sync,
{
    #[inline(always)]
    fn fill<'a>(&self, index: usize, first: Region<'a, A>, second: Region<'a, B>) -> (Filled<'a, A>, Filled<'a, B>) {
        self(index, first, second)
    }
}

/// As [`append`], for two vectors whose regions are filled together, by calls
/// that cannot fail: with many small regions, a result for each costs time.
#[inline]
pub fn append_pair<A: Send, B: Send>(
    par: &Par,
    out: (&mut Vec<A>, &mut Vec<B>),
    lens: impl Iterator<Item = (usize, usize)> + Clone,
    fill: impl for<'a> Fn(usize, Region<'a, A>, Region<'a, B>) -> (Filled<'a, A>, Filled<'a, B>) + Sync,
) {
    append_parts(par, out, lens, &fill);
}

/// As [`append_pair`].
pub fn append_parts<A: Send, B: Send>(
    par: &Par,
    (first, second): (&mut Vec<A>, &mut Vec<B>),
    lens: impl Iterator<Item = (usize, usize)> + Clone,
    parts: &impl FillPair<A, B>,
) {
    let totals = (total(lens.clone().map(|len| len.0)), total(lens.clone().map(|len| len.1)));
    first.reserve(totals.0);
    second.reserve(totals.1);
    let mut rest = (first.spare_capacity_mut(), second.spare_capacity_mut());
    let mut regions = Vec::with_capacity(lens.size_hint().0);
    regions.extend(lens.map(|len| (Region::split(&mut rest.0, len.0), Region::split(&mut rest.1, len.1))));
    let given = regions.iter().fold((0, 0), |sum, (a, b)| (sum.0 + a.slots.len(), sum.1 + b.slots.len()));
    assert_eq!(given, totals, "the lengths changed");
    par.into_iter(regions).enumerate().for_each(|(index, (a, b))| {
        let _filled = parts.fill(index, a, b);
    });
    // SAFETY: as in `append`. If `A` is `B` a call may return its two regions
    // swapped, but it still returned both.
    unsafe {
        first.set_len(first.len() + totals.0);
        second.set_len(second.len() + totals.1);
    }
}

fn total(mut lens: impl Iterator<Item = usize>) -> usize {
    lens.try_fold(0usize, |sum, len| sum.checked_add(len)).expect("region lengths overflow")
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_test_support_par::install;
    use std::convert::Infallible;

    fn with_par<R: Send>(f: impl FnOnce(&Par) -> R + Send) -> R {
        install(&rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap(), f)
    }

    #[test]
    fn regions_follow_the_old_elements_in_order() {
        let mut out = vec!["old".to_string()];
        let lens = [2, 0, 3, 1];
        let Ok(results) = with_par(|par| {
            append(par, &mut out, lens, |index, mut region| {
                let len = region.remaining();
                if index % 2 == 0 {
                    region.extend((0..len).map(|at| format!("{index}.{at}")));
                } else {
                    (0..len).for_each(|at| region.push(format!("{index}.{at}")));
                }
                Ok::<_, Infallible>((region.finish(), index * 10))
            })
        });
        assert_eq!(out, ["old", "0.0", "0.1", "2.0", "2.1", "2.2", "3.0"]);
        assert_eq!(results, [0, 10, 20, 30]);
    }

    #[test]
    fn slices_repeats_and_later_changes_reach_the_vector() {
        let mut out = vec![9u8];
        let Ok(_) = with_par(|par| {
            append(par, &mut out, chunk_lens(10, 4), |index, mut region| {
                region.extend_from_slice(&[1]);
                region.extend_with(region.remaining(), 7);
                let mut filled = region.finish();
                filled[1] = index as u8;
                Ok::<_, Infallible>((filled, ()))
            })
        });
        assert_eq!(out, [9, 1, 0, 7, 7, 1, 1, 7, 7, 1, 2]);
        assert_eq!(chunk_lens(0, 4).count(), 0);
        assert_eq!(chunk_lens(8, 4).collect::<Vec<_>>(), [4, 4]);
    }

    #[test]
    fn pairs_keep_their_own_lengths() {
        let (mut a, mut b) = (vec![0u8], Vec::<u32>::new());
        with_par(|par| {
            append_pair(par, (&mut a, &mut b), [(3, 1), (0, 2)].into_iter(), |index, mut a, mut b| {
                a.extend_with(a.remaining(), index as u8 + 1);
                b.extend_with(b.remaining(), index as u32 + 5);
                (a.finish(), b.finish())
            })
        });
        assert_eq!((a, b), (vec![0, 1, 1, 1], vec![5, 6, 6]));
    }

    #[test]
    fn the_first_error_leaves_the_vector_as_it_was() {
        let mut out = vec![1u8];
        let result = with_par(|par| {
            append(par, &mut out, [1; 8], |index, mut region| {
                region.push(0);
                if index >= 3 { Err(index) } else { Ok((region.finish(), ())) }
            })
        });
        assert_eq!((result, out), (Err(3), vec![1]));
    }

    fn panics(fill: impl for<'a> Fn(usize, Region<'a, u8>) -> Filled<'a, u8> + Sync + Send) -> String {
        let mut out = vec![1u8];
        let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            with_par(|par| append(par, &mut out, [2], |at, region| Ok::<_, Infallible>((fill(at, region), ()))))
        }))
        .unwrap_err();
        assert_eq!(out, [1]);
        payload.downcast_ref::<String>().cloned().unwrap_or_else(|| payload.downcast_ref::<&str>().unwrap().to_string())
    }

    #[test]
    fn underfilled_and_overfilled_regions_panic() {
        let short = panics(|_, mut region| {
            region.push(1);
            region.finish()
        });
        assert!(short.contains("not filled"), "{short}");
        let long = panics(|_, mut region| {
            region.extend([1, 2, 3]);
            region.finish()
        });
        assert!(long.contains("too many"), "{long}");
        panics(|_, mut region| {
            region.extend_from_slice(&[1, 2, 3]);
            region.finish()
        });
    }
}
