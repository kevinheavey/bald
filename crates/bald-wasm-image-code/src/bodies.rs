//! Write prelaid-out function bodies in parallel.

use anyhow::{Context, Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_binary::binary::uint_bytes;

/// Fill the already planned native-function portion of CODE. The count prefix
/// and synthetic function prefix are already in `output`.
/// Jobs own disjoint, consecutive output spans, with at most four jobs per
/// existing worker. No per-function staging buffer or unbounded result queue.
pub(crate) fn code_bodies(
    par: &bald_par::Par,
    output: &mut Vec<u8>,
    functions: &[Ref],
    end: usize,
    range: impl Fn(Ref) -> Result<std::ops::Range<usize>> + Sync,
    write: impl Fn(Ref, &mut [u8]) -> Result<()> + Sync,
    pool: Option<&rayon::ThreadPool>,
) -> Result<()> {
    use rayon::prelude::*;
    let start = output.len();
    ensure!(end >= start, "invalid planned code size");
    if functions.is_empty() {
        ensure!(end == start, "code bytes without functions");
        return Ok(());
    }
    let pool = pool.filter(|pool| pool.current_num_threads() > 1 && functions.len() > 1 && end - start >= 128 * 1024);
    let jobs = pool.map_or(1, |pool| pool.current_num_threads().saturating_mul(4)).min(functions.len());
    output.resize(end, 0);
    let mut spans = Vec::with_capacity(jobs);
    let mut remaining = &mut output[start..];
    let mut cursor = start;
    for functions in functions.chunks(functions.len().div_ceil(jobs)) {
        let end = range(*functions.last().unwrap())?.end;
        let size = end.checked_sub(cursor).context("invalid code span order")?;
        let (bytes, rest) = remaining.split_at_mut_checked(size).context("code span exceeds planned output")?;
        spans.push((functions, cursor, bytes));
        remaining = rest;
        cursor = end;
    }
    ensure!(remaining.is_empty(), "code size changed after layout");
    let fill = |(functions, mut cursor, mut bytes): (&[Ref], usize, &mut [u8])| -> Result<()> {
        for &key in functions {
            let range = range(key)?;
            let size = range.end.checked_sub(range.start).context("invalid code body range")?;
            let (header, header_len) = uint_bytes(size.try_into()?);
            let header = &header[..header_len];
            ensure!(cursor.checked_add(header.len()) == Some(range.start), "code header changed after layout");
            let (prefix, rest) = bytes.split_at_mut_checked(header.len()).context("invalid code header range")?;
            prefix.copy_from_slice(header);
            let (body, rest) = rest.split_at_mut_checked(size).context("invalid code body range")?;
            write(key, body)?;
            bytes = rest;
            cursor = range.end;
        }
        ensure!(bytes.is_empty(), "unwritten code span");
        Ok(())
    };
    if let Some(pool) = pool {
        // Keep errors in original function order, not worker completion order.
        let results: Vec<_> = par.install_in(pool, |par| par.into_iter(spans).map(fill).collect());
        for result in results {
            result?;
        }
    } else {
        for span in spans {
            fill(span)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_wasm_binary::binary::blob;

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
                        |(_, i)| Ok(ranges[i].clone()),
                        |(_, i), output| {
                            if rayon::current_thread_index().is_some() {
                                in_pool.store(true, Ordering::Relaxed);
                            }
                            output.copy_from_slice(&bodies[i]);
                            Ok(())
                        },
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
                        |(_, i)| Ok(ranges[i].clone()),
                        |(_, i), _| {
                            if i == 0 {
                                std::thread::sleep(std::time::Duration::from_millis(1));
                                anyhow::bail!("first body");
                            }
                            anyhow::ensure!(i != bodies.len() - 1, "last body");
                            Ok(())
                        },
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
                |_| unreachable!(),
                |_, _| unreachable!(),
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
                    |_| Ok(range.clone()),
                    |_, _| Ok(()),
                    None
                ))
                .is_err()
            );
        }
    }
}
