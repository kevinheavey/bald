"""Record the actual comparison across a relaxed RISC-V contribution."""

CAPTURE = """
                    if let Some(deletions) = pb.deletions.get(&section)
                        && std::path::Path::new("observe-relax").is_dir()
                        && observes("regions.o")
                    {
                        let &(off, extent) = pb.jobs.get(&section).unwrap();
                        let off = usize::try_from(off).unwrap();
                        let extent = usize::try_from(extent).unwrap();
                        let view = windows.view();
                        let tag = match &comparison {
                            Comparison::Unchanged => 0,
                            Comparison::Changed => 1,
                            Comparison::Gaps(_) => panic!("relaxation selected bounded comparison"),
                        };
                        let mut record = Vec::new();
                        for n in [i, sec.body.offset, off, sec.body.len, extent,
                                  view.len(), deletions.len(), tag] {
                            record.extend_from_slice(&(n as u64).to_le_bytes());
                        }
                        record.extend_from_slice(&data[sec.body.offset..sec.body.offset+sec.body.len]);
                        record.extend_from_slice(&output[off..off+extent]);
                        for range in view.iter() {
                            for n in [range.start, range.end] {
                                record.extend_from_slice(&(n as u64).to_le_bytes());
                            }
                        }
                        for &(start, count) in deletions {
                            for n in [start, count] {
                                record.extend_from_slice(&u64::from(n).to_le_bytes());
                            }
                        }
                        use std::io::Write as _;
                        let file = std::fs::File::create_new(format!("observe-relax/{i}"));
                        file.unwrap().write_all(&record).unwrap();
                    }
"""
