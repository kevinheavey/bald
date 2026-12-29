//! Write prelaid-out function bodies in parallel.

use anyhow::{Context, Result, bail, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_binary::binary::uint_bytes;
use rayon::prelude::*;

/// Function bodies whose places layout has planned.
pub(crate) trait Bodies: Sync {
    /// Where a body goes in the output. Its size is in front of that.
    fn range(&self, function: Ref) -> Result<std::ops::Range<usize>>;
    /// Write a body over its place.
    fn write(&self, function: Ref, body: &mut [u8]) -> Result<()>;
}

/// Fill the already planned native-function portion of CODE. The count prefix
/// and synthetic function prefix are already in `output`.
/// Jobs own disjoint, consecutive output spans, with at most four jobs per
/// existing worker. No per-function staging buffer or unbounded result queue.
pub(crate) fn code_bodies<B: Bodies>(
    par: &bald_par::Par,
    output: &mut Vec<u8>,
    functions: &[Ref],
    end: usize,
    bodies: &B,
    pool: Option<&rayon::ThreadPool>,
) -> Result<()> {
    let start = output.len();
    ensure!(end >= start, "invalid planned code size");
    if functions.is_empty() {
        ensure!(end == start, "code bytes without functions");
        return Ok(());
    }
    output.resize(end, 0);
    match pool {
        Some(pool) if pool.current_num_threads() > 1 && end - start >= 128 * 1024 => {
            let jobs = pool.current_num_threads().saturating_mul(4);
            let bytes = std::mem::take(output);
            *output = par.install_in(pool, |par| share(par, bodies, functions, start, bytes, jobs))?;
            Ok(())
        }
        _ => fill(bodies, functions, start, &mut output[start..]),
    }
}

/// Functions behind each other, where the size of the first one goes, and the bytes for all of them.
struct Span<'a> {
    functions: &'a [Ref],
    start: usize,
    bytes: &'a mut [u8],
}

/// `fill` from `start` to the end of `output`, in up to `jobs` parts at once. Errors keep the order of functions, not that of workers.
fn share<B: Bodies>(
    par: &bald_par::Par,
    bodies: &B,
    functions: &[Ref],
    start: usize,
    mut output: Vec<u8>,
    jobs: usize,
) -> Result<Vec<u8>> {
    let count = functions.len().div_ceil(jobs.min(functions.len()));
    let starts = starts(bodies, functions, count, start, output.len())?;
    let mut rest = &mut output[start..];
    let spans: Vec<Span<'_>> = (functions.chunks(count).zip(&starts))
        .map(|(functions, &(start, size))| {
            let (bytes, tail) = std::mem::take(&mut rest).split_at_mut(size);
            rest = tail;
            Span { functions, start, bytes }
        })
        .collect();
    let results: Vec<Result<()>> =
        par.into_iter(spans).map(|span| fill(bodies, span.functions, span.start, span.bytes)).collect();
    for result in results {
        result?;
    }
    Ok(output)
}

/// Where each part of `count` functions starts, and how many bytes it has. All end at `size`.
fn starts<B: Bodies>(
    bodies: &B,
    functions: &[Ref],
    count: usize,
    start: usize,
    size: usize,
) -> Result<Vec<(usize, usize)>> {
    let mut starts = Vec::with_capacity(functions.len().div_ceil(count));
    let mut at = start;
    for part in functions.chunks(count) {
        let end = bodies.range(part[part.len() - 1])?.end;
        starts.push((at, end.checked_sub(at).context("invalid code span order")?));
        at = end;
    }
    ensure!(at == size, "code size changed after layout");
    Ok(starts)
}

/// Write these functions behind each other, each with its size. The first size goes to `start`, and `bytes` begins there.
fn fill<B: Bodies>(bodies: &B, functions: &[Ref], start: usize, bytes: &mut [u8]) -> Result<()> {
    let mut end = start;
    for &function in functions {
        end = put(bodies, function, start, end, bytes)?;
    }
    ensure!(end - start == bytes.len(), "unwritten code span");
    Ok(())
}

/// Write one function at `at` and return where it ends.
#[inline]
fn put<B: Bodies>(bodies: &B, function: Ref, start: usize, at: usize, bytes: &mut [u8]) -> Result<usize> {
    let range = bodies.range(function)?;
    let size = range.end.checked_sub(range.start).context("invalid code body range")?;
    let (header, header_len) = uint_bytes(size.try_into()?);
    ensure!(at.checked_add(header_len) == Some(range.start), "code header changed after layout");
    let Some(bytes) = bytes.get_mut(at - start..range.end - start) else {
        bail!("invalid code body range");
    };
    let (prefix, body) = bytes.split_at_mut(header_len);
    prefix.copy_from_slice(&header[..header_len]);
    bodies.write(function, body)?;
    Ok(range.end)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_wasm_binary::binary::blob;

    struct Test<R, W>(R, W);
    impl<R, W> Bodies for Test<R, W>
    where
        R: Fn(Ref) -> Result<std::ops::Range<usize>> + Sync,
        W: Fn(Ref, &mut [u8]) -> Result<()> + Sync,
    {
        fn range(&self, function: Ref) -> Result<std::ops::Range<usize>> {
            self.0(function)
        }
        fn write(&self, function: Ref, body: &mut [u8]) -> Result<()> {
            self.1(function, body)
        }
    }

    #[test]
    fn planned_code_matches_buffered_headers_and_keeps_error_order() {
        use std::sync::atomic::{AtomicBool, Ordering};
        let bodies: Vec<_> = (0..129).map(|i| vec![i as u8; [0, 1, 127, 128, 16383, 16384][i % 6]]).collect();
        let functions: Vec<_> = (0..bodies.len()).map(|i| (0, i)).collect();
        let prefix = b"existing count prefix".to_vec();
        let mut expected = prefix.clone();
        let mut ranges = Vec::new();
        for bytes in &bodies {
            blob(&mut expected, bytes);
            ranges.push(expected.len() - bytes.len()..expected.len());
        }
        for threads in [1, 2, 8] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            for pool in [None, Some(&pool)] {
                let mut output = prefix.clone();
                let in_pool = AtomicBool::new(false);
                bald_test_support_par::par(|par| {
                    code_bodies(
                        par,
                        &mut output,
                        &functions,
                        expected.len(),
                        &Test(
                            |(_, i): Ref| Ok(ranges[i].clone()),
                            |(_, i): Ref, output: &mut [u8]| {
                                if rayon::current_thread_index().is_some() {
                                    in_pool.store(true, Ordering::Relaxed);
                                }
                                output.copy_from_slice(&bodies[i]);
                                Ok(())
                            },
                        ),
                        pool,
                    )
                })
                .unwrap();
                assert_eq!(output, expected);
                assert_eq!(in_pool.load(Ordering::Relaxed), pool.is_some() && threads > 1);

                let mut output = prefix.clone();
                let error = bald_test_support_par::par(|par| {
                    code_bodies(
                        par,
                        &mut output,
                        &functions,
                        expected.len(),
                        &Test(
                            |(_, i): Ref| Ok(ranges[i].clone()),
                            |(_, i): Ref, _: &mut [u8]| {
                                if i == 0 {
                                    std::thread::sleep(std::time::Duration::from_millis(1));
                                    anyhow::bail!("first body");
                                }
                                anyhow::ensure!(i != bodies.len() - 1, "last body");
                                Ok(())
                            },
                        ),
                        pool,
                    )
                })
                .unwrap_err();
                assert_eq!(error.to_string(), "first body");
            }
        }
    }

    #[test]
    fn planned_code_rejects_inconsistent_ranges() {
        assert!(
            bald_test_support_par::par(|par| code_bodies(
                par,
                &mut vec![],
                &[],
                1,
                &Test(|_: Ref| unreachable!(), |_: Ref, _: &mut [u8]| unreachable!()),
                None
            ))
            .is_err()
        );
        for (end, range) in [(3, 2..4), (3, 2..3), (3, 1..2)] {
            assert!(
                bald_test_support_par::par(|par| code_bodies(
                    par,
                    &mut vec![],
                    &[(0, 0)],
                    end,
                    &Test(|_: Ref| Ok(range.clone()), |_: Ref, _: &mut [u8]| Ok(())),
                    None
                ))
                .is_err()
            );
        }
    }
}
