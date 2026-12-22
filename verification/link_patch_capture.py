"""Save validated in-place operations before the first production write."""

ANCHOR = "let (operations, build_id_range) = validated.into_parts();"

# The record for a Window carries the raw input and protected intervals,
# before copy_window turns their complement into writes. The checker does
# that expansion independently. Gaps and Resize already supply explicit
# source runs. Preserve the Rust operation order, including slack fills
# before any post-resize relocation writes.
CAPTURE = """
        {
            assert!(build_id_range.is_none(), "patch capture requires --build-id=none");
            let mut record = Vec::new();
            for value in [map.len(), 0] {
                record.extend_from_slice(&(value as u64).to_le_bytes());
            }
            let mut count = 0u64;
            let mut copy = |at: usize, bytes: &[u8], windows: &[std::ops::Range<usize>]| {
                for value in [at, bytes.len(), windows.len()] {
                    record.extend_from_slice(&(value as u64).to_le_bytes());
                }
                record.extend_from_slice(bytes);
                for window in windows {
                    for value in [window.start, window.end] {
                        record.extend_from_slice(&(value as u64).to_le_bytes());
                    }
                }
                count += 1;
            };
            let fill = |from: usize, to: usize| {
                let mut bytes = vec![0; to - from];
                if exec_ranges.iter().any(|&(a, b)| from >= a && to <= b) {
                    bald_elf_code_fill::code_fill_for(arch, lld, &mut bytes, from as u64);
                }
                bytes
            };
            for op in &operations {
                match op {
                    ValidatedPatchOperation::Window(p) => {
                        let windows: Vec<_> = p.relative_windows().iter()
                            .map(|w| w.start..w.end).collect();
                        copy(p.output().as_range().start, p.input(), &windows);
                        let (a,b) = (p.output().end(),p.slot().end());
                        if a < b { copy(a, &fill(a,b), &[]); }
                    }
                    ValidatedPatchOperation::Gaps(p) => {
                        for part in p.copies() {
                            copy(part.output().as_range().start, part.input(), &[]);
                        }
                        let (a,b) = (p.output().end(),p.slot().end());
                        if a < b { copy(a, &fill(a,b), &[]); }
                    }
                    ValidatedPatchOperation::FieldWrite(w) => {
                        copy(w.output().as_range().start, w.bytes(), &[]);
                    }
                    ValidatedPatchOperation::Resize(p) => {
                        copy(p.output().as_range().start, p.input(), &[]);
                        let (a,b) = (p.output().end(),p.slot().end());
                        if a < b { copy(a, &fill(a,b), &[]); }
                        for w in p.writes() {
                            copy(w.output().as_range().start, w.bytes(), &[]);
                        }
                    }
                    ValidatedPatchOperation::CodeRewrites(_) => panic!("unsupported code rewrite"),
                }
            }
            record[8..16].copy_from_slice(&count.to_le_bytes());
            std::fs::write("obs-patch-before", &map[..]).unwrap();
            std::fs::write("obs-patch-plan", record).unwrap();
            eprintln!("BALD_PATCH {count}");
            if std::path::Path::new("record-groups").is_file() {
                use std::fmt::Write as _;
                let mut headers = String::new();
                for op in &operations {
                    let (tag, output, slot, copies) = match op {
                        ValidatedPatchOperation::Window(w) => ('w', w.output(), w.slot(), 1),
                        ValidatedPatchOperation::Gaps(g) => ('g', g.output(), g.slot(), g.copies().len()),
                        _ => panic!("unexpected operation in grouped capture"),
                    };
                    assert_eq!(output.as_range(), slot.as_range());
                    let range = output.as_range();
                    writeln!(headers, "{tag} {} {} {copies}", range.start, range.end).unwrap();
                }
                std::fs::write("obs-patch-groups", headers).unwrap();
            }
        }"""
