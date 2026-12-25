"""Record same-size comparison operands and the Rust verdict before validation."""

CRATE = "bald-input-cache-patch-plan"
ANCHOR = ("compare_output(windows.view(), sec, data, pb.jobs.get(&section), "
          "pb.deletions.get(&section), output)")

# The comparison does not know which file it is for, so note the path where the plan of a file starts, on the same thread.
STATE_ANCHOR = "/// Shape-check one changed object against its cached fingerprint and build"
STATE = """std::thread_local! { static OBSERVED: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) }; }
fn observes(path: &str) -> bool { OBSERVED.with(|observed| *observed.borrow() == path) }

"""
START = "let pb = decode_patch_blob(cached.patch)?;"
NOTE = "OBSERVED.with(|observed| *observed.borrow_mut() = c.path.to_owned());\n    "

# Restrict this extra I/O to the focused trace. Each file describes a
# single decision, including an unchanged section which leaves no write.
CAPTURE = """
                    if sec.body.len != 0 && std::path::Path::new("observe-decisions").is_dir() {
                        assert!(observes("regions.o"));
                        let &(at, len) = pb.jobs.get(&section).unwrap();
                        let at = usize::try_from(at).unwrap();
                        let len = usize::try_from(len).unwrap();
                        assert_eq!(len, sec.body.len);
                        assert!(!pb.deletions.contains_key(&section));
                        let (tag, copies): (usize, &[bald_input_patch_spans::GapCopy]) = match &comparison {
                            Comparison::Unchanged => (0, &[]),
                            Comparison::Changed => (1, &[]),
                            Comparison::Gaps(ws) => (2, ws),
                        };
                        let ranges = windows.view();
                        let mut record = Vec::new();
                        for n in [i, sec.body.offset, at, len, ranges.len(),
                                  usize::from(sec.executable), tag, copies.len()] {
                            record.extend_from_slice(&(n as u64).to_le_bytes());
                        }
                        record.extend_from_slice(&data[sec.body.offset..sec.body.offset+len]);
                        record.extend_from_slice(&output[at..at+len]);
                        for range in ranges.iter() {
                            for n in [range.start, range.end] {
                                record.extend_from_slice(&(n as u64).to_le_bytes());
                            }
                        }
                        for copy in copies {
                            for n in [copy.input_start, copy.input_end, copy.output_start] {
                                record.extend_from_slice(&(n as u64).to_le_bytes());
                            }
                        }
                        use std::io::Write as _;
                        let path = format!("observe-decisions/{i}");
                        std::fs::File::create_new(path).unwrap().write_all(&record).unwrap();
                    }
"""
