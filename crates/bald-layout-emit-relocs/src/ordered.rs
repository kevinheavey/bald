use anyhow::{Context, Result};
use bald_elf_abi::Rela;
use bald_layout_records::relocations::Relocations;
use bald_layout_types::{OutputRelocationPlan, OutputRelocationSection};
use bald_par::{Par, ParIteratorExt};
use rayon::prelude::*;
use std::ops::Range;

/// A cursor over the unwritten part of one file's contribution. Its only
/// operations consume positions by writing the corresponding records.
pub struct Records<'a>(&'a mut [Rela]);

impl Records<'_> {
    #[inline]
    pub fn push(&mut self, record: Rela) {
        *self.0.split_off_first_mut().expect("relocation fits its table") = record;
    }

    /// Emit independent records concurrently. Inspect errors in record order.
    pub fn independent(
        &mut self,
        par: &Par,
        n: usize,
        chunk: usize,
        emit: impl Fn(Range<usize>, &mut Records<'_>) -> Result<()> + Sync,
    ) -> Result<()> {
        // Reborrow the prefix. Even a failed or unwound callback must leave
        // the cursor unchanged until every part has been filled successfully.
        let checks: Vec<_> = par
            .chunks_mut(&mut self.0[..n], chunk)
            .enumerate()
            .map(|(i, part)| {
                let start = i * chunk;
                let mut dst = Records(part);
                emit(start..start + dst.0.len(), &mut dst)?;
                anyhow::ensure!(dst.0.is_empty(), "short relocation run");
                Ok::<_, anyhow::Error>(())
            })
            .collect();
        for check in checks {
            check?;
        }
        let _ = self.0.split_off_mut(..n).unwrap();
        Ok(())
    }
}

/// With no more tables than this each file has a cursor for every one, found
/// without a search.
const NARROW: usize = 32;

/// One file's cursors, by table. It may lack those that would be empty.
pub struct Row<'a> {
    used: Vec<(usize, Records<'a>)>,
    unused: Records<'a>,
}

impl Row<'_> {
    #[inline]
    fn at(&self, table: usize) -> Option<usize> {
        if self.used.get(table).is_some_and(|used| used.0 == table) {
            return Some(table);
        }
        self.used.binary_search_by_key(&table, |used| used.0).ok()
    }
}

impl<'a> std::ops::Index<usize> for Row<'a> {
    type Output = Records<'a>;

    fn index(&self, table: usize) -> &Records<'a> {
        self.at(table).map_or(&self.unused, |at| &self.used[at].1)
    }
}

impl std::ops::IndexMut<usize> for Row<'_> {
    fn index_mut(&mut self, table: usize) -> &mut Self::Output {
        match self.at(table) {
            Some(at) => &mut self.used[at].1,
            None => &mut self.unused,
        }
    }
}

/// Each file fills slices of the final output tables in input order.
/// `count` sets the exact number of records per table for that file.
/// `emit` must fill every slice. Short writes return an error and writing
/// beyond a slice panics before the first out-of-range write.
pub fn tables(
    par: &Par,
    plans: &[OutputRelocationPlan],
    files: usize,
    count: impl Fn(usize, &mut [usize]) -> Result<()> + Sync,
    emit: impl Fn(&Par, usize, &mut Row<'_>) -> Result<()> + Sync,
) -> Result<Vec<OutputRelocationSection>> {
    let width = plans.len();
    if width == 0 {
        return Ok(Vec::new());
    }
    files.checked_mul(width).context("too many file and relocation table pairs")?;
    // Each file's tables with their counts. One file rarely adds to many of
    // thousands of tables, so those it leaves alone are not kept.
    let counts: Vec<Vec<(usize, usize)>> = (par.into_iter(0..files))
        .map_init(
            || vec![0; width],
            |row, file| {
                count(file, row)?;
                let used = row.iter().copied().enumerate().filter(|&(_, n)| n != 0 || width <= NARROW).collect();
                row.fill(0);
                Ok::<_, anyhow::Error>(used)
            },
        )
        .collect::<Result<_>>()?;
    let mut sizes = vec![(0usize, 0usize); width];
    for &(table, n) in counts.iter().flatten() {
        let (total, largest) = &mut sizes[table];
        *total = total.checked_add(n).context("too many retained relocation records")?;
        *largest = n.max(*largest);
    }
    let mut tables = Vec::with_capacity(width);
    for (total, largest) in sizes {
        tables.push(zeroed_table(par, total, largest).context("cannot allocate retained relocation table")?);
    }
    let mut tails: Vec<_> = tables.iter_mut().map(|table| table.as_mut_slice()).collect();
    let mut rows: Vec<_> = (counts.into_iter())
        .map(|used| {
            let used = used.into_iter().map(|(table, n)| {
                (table, Records(tails[table].split_off_mut(..n).expect("contributions fit the relocation table")))
            });
            Row { used: used.collect(), unused: Records(&mut []) }
        })
        .collect();
    assert!(tails.iter().all(|tail| tail.is_empty()));
    par.iter_mut(&mut rows).enumerate().try_for_each_par(|par, (i, row)| {
        emit(par, i, row)?;
        anyhow::ensure!(row.used.iter().all(|(_, cursor)| cursor.0.is_empty()), "short relocation table");
        Ok::<_, anyhow::Error>(())
    })?;
    drop(rows);
    Ok(plans
        .iter()
        .zip(tables)
        .map(|(plan, table)| OutputRelocationSection { section: plan.section, target: plan.target, entries: table })
        .collect())
}

/// Below 256 KiB a mapping or an extra pass costs too much. A busy
/// allocator can still clear 22–28 MiB tables on the calling thread
/// (see the Blender and Godot profiles in performance-notes.md).
fn zeroed_table(par: &Par, total: usize, largest: usize) -> Option<Relocations> {
    use bytemuck::Zeroable;

    let bytes = std::alloc::Layout::array::<Rela>(total).ok()?.size();
    if cfg!(all(target_os = "linux", target_env = "gnu", target_pointer_width = "64"))
        && (256 << 10..32 << 20).contains(&bytes)
    {
        // When one file owns most of the table, one worker may take
        // most of the page faults. Spread them out before it starts.
        if largest > total / 2 && rayon::current_num_threads() > 1 {
            let mut table = Vec::new();
            table.try_reserve_exact(total).ok()?;
            par.into_iter(0..total).with_min_len(4096).map(|_| Rela::zeroed()).collect_into_vec(&mut table);
            return Some(table.into());
        }
        // Otherwise let each writer first touch its own pages.
        if let Some(table) = Relocations::try_mapped(total) {
            return Some(table);
        }
    }
    bytemuck::allocation::try_zeroed_vec(total).ok().map(Relocations::from)
}

#[cfg(test)]
mod tests {
    use super::tables;
    use bald_elf_abi::Rela;
    use bald_layout_merge_types::OutputSectionId;
    use bald_layout_types::OutputRelocationPlan;
    use bald_par::Par;

    fn plan(section: usize, count: usize) -> OutputRelocationPlan {
        let id = OutputSectionId::from_usize_unchecked;
        OutputRelocationPlan { section: id(section), target: id(section + 2), count }
    }

    fn record(offset: u64) -> Rela {
        Rela { r_offset: offset, r_info: 0, r_addend: 0 }
    }

    #[test]
    fn each_file_emits_into_its_own_range_of_each_table() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
        let result = Par::install(&pool, |par| {
            tables(
                par,
                &[plan(0, 28), plan(1, 8)],
                8,
                |fi, row| {
                    row[0] = fi;
                    row[1] = 1;
                    Ok(())
                },
                |par, fi, row| {
                    row[1].push(record(fi as u64));
                    row[0].independent(par, fi, 2, |range, out| {
                        for index in range {
                            out.push(record((fi * 100 + index) as u64));
                        }
                        Ok(())
                    })
                },
            )
        })
        .unwrap();
        let offsets = |i: usize| result[i].entries.iter().map(|r| r.r_offset).collect::<Vec<_>>();
        assert_eq!(offsets(0), (0..8).flat_map(|fi| (0..fi).map(move |i| fi * 100 + i)).collect::<Vec<_>>());
        assert_eq!(offsets(1), (0..8).collect::<Vec<_>>());
    }

    #[test]
    fn a_file_may_add_to_few_of_many_tables() {
        const N: usize = 3000;
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        // File `i` adds a record to table `i` and one to table `7 * i`.
        let used = |fi: usize| [fi, 7 * fi % N];
        #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
        let result = Par::install(&pool, |par| {
            let plans: Vec<_> = (0..N).map(|i| plan(i, 2)).collect();
            tables(
                par,
                &plans,
                N,
                |fi, row| {
                    used(fi).into_iter().for_each(|table| row[table] += 1);
                    Ok(())
                },
                |_, fi, row| {
                    used(fi).into_iter().for_each(|table| row[table].push(record(fi as u64)));
                    // A section without records may ask for a table it does not add to.
                    assert!(row[(fi + 1) % N].0.is_empty() || used(fi)[1] == (fi + 1) % N);
                    Ok(())
                },
            )
        })
        .unwrap();
        let mut expected = vec![Vec::new(); N];
        for fi in 0..N {
            used(fi).into_iter().for_each(|table| expected[table].push(fi as u64));
        }
        for (table, expected) in result.iter().zip(expected) {
            assert!(table.entries.iter().map(|r| r.r_offset).eq(expected));
        }
    }

    #[test]
    fn oversized_tables_fail_before_writing() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
        Par::install(&pool, |par| {
            let check = |files| {
                tables(
                    par,
                    &[plan(0, 0), plan(1, 0)],
                    files,
                    |_, row| {
                        row[0] = usize::MAX;
                        Ok(())
                    },
                    |_, _, _| unreachable!(),
                )
                .err()
                .unwrap()
                .to_string()
            };
            assert_eq!(check(usize::MAX), "too many file and relocation table pairs");
            assert_eq!(check(2), "too many retained relocation records");
            // The record count fits usize, but the byte length does not.
            assert_eq!(check(1), "cannot allocate retained relocation table");
        });
    }

    #[test]
    fn intermediate_tables_start_zeroed_even_with_one_dominant_file() {
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
            Par::install(&pool, |par| {
                for (total, largest) in [(0, 0), (16_384, 256), (16_385, 16_384)] {
                    let entries = super::zeroed_table(par, total, largest).unwrap();
                    assert_eq!(entries.len(), total);
                    assert!(entries.iter().all(|r| r.r_offset == 0 && r.r_info == 0 && r.r_addend == 0));
                }
                assert!(super::zeroed_table(par, usize::MAX, usize::MAX).is_none());
            });
        }
    }

    #[test]
    fn large_tables_preserve_file_order_and_reject_a_missing_record() {
        const ROWS: usize = 64;
        const RECORDS: usize = 256;
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
        Par::install(&pool, |par| {
            let build = |skip_one: bool| {
                tables(
                    par,
                    &[plan(0, ROWS * RECORDS)],
                    ROWS,
                    |_, row| {
                        row[0] = RECORDS;
                        Ok(())
                    },
                    |_, file, row| {
                        let count = RECORDS - usize::from(skip_one && file == 3);
                        for i in 0..count {
                            row[0].push(record((file * RECORDS + i) as u64));
                        }
                        Ok(())
                    },
                )
            };
            let tables = build(false).unwrap();
            let entries = &tables[0].entries;
            assert_eq!(entries.len(), ROWS * RECORDS);
            assert!(entries.iter().enumerate().all(|(i, entry)| entry.r_offset == i as u64));
            assert_eq!(build(true).err().unwrap().to_string(), "short relocation table");
        });
    }

    #[test]
    fn unsuccessful_runs_leave_the_range_unfilled() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
        Par::install(&pool, |par| {
            let result = tables(
                par,
                &[plan(0, 40)],
                1,
                |_, row| {
                    row[0] = 40;
                    Ok(())
                },
                |par, _, row| {
                    let error = row[0]
                        .independent(par, 40, 4, |range, out| {
                            for i in range {
                                if i == 5 || i == 17 {
                                    anyhow::bail!("bad record {i}");
                                }
                                out.push(record(i as u64));
                            }
                            Ok(())
                        })
                        .unwrap_err();
                    assert_eq!(error.to_string(), "bad record 5");
                    assert!(row[0].independent(par, 40, 4, |_, _| Ok(())).is_err());
                    Ok(())
                },
            );
            assert_eq!(result.err().unwrap().to_string(), "short relocation table");
        });
    }
}
