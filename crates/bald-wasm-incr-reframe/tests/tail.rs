use bald_wasm_binary::binary::{name, section, uint};
use bald_wasm_incr_reframe::tail::plan;
use bald_wasm_incr_state::offsets::Encoded;
use std::collections::BTreeMap;
use std::io::Cursor;

fn body(len: u32) -> Vec<u8> {
    let mut body = vec![1; len as usize];
    body[0] = 0;
    body[len as usize - 1] = 11;
    body
}

fn sample(lengths: &[u32]) -> (Vec<u8>, Vec<u64>) {
    let mut image = b"\0asm\x01\0\0\0".to_vec();
    let mut starts = Vec::new();
    let mut code = Vec::new();
    uint(&mut code, lengths.len() as u32);
    for &len in lengths {
        uint(&mut code, len);
        starts.push(code.len() as u64);
        code.extend(body(len));
    }
    section(&mut image, 10, &code);
    let mut custom = Vec::new();
    name(&mut custom, ".debug_info");
    custom.extend([9; 1000]);
    section(&mut image, 0, &custom);
    let image = bald_wasm_room::reserve(&image).unwrap();
    let code = bald_wasm_room::sections(&image).unwrap().into_iter().find(|s| s.id == 10).unwrap();
    for at in &mut starts {
        *at += code.payload as u64;
    }
    (image, starts)
}

fn row(at: u64, body: u64) -> [u8; 40] {
    let words = [at, body, 0, 0, 4].map(u64::to_le_bytes);
    words.as_flattened().try_into().unwrap()
}

#[test]
fn the_suffix_and_body_starts_match_a_full_link() {
    let old = [9, 127, 144, 74, 128, 222];
    let (image, starts) = sample(&old);
    let offsets = [row((image.len() - 12) as u64, starts[0])];
    let offsets = Encoded::parse(&offsets).unwrap();
    for after in [
        [9, 128, 144, 74, 128, 222],
        [9, 16, 144, 74, 100, 222],
        [9, 192, 144, 74, 63, 222],
        [9, 127, 144, 74, 128, 40],
    ] {
        let changes: BTreeMap<u64, Vec<u8>> =
            (0..starts.len()).filter(|&i| old[i] != after[i]).map(|i| (starts[i], body(after[i]))).collect();
        let mut file = Cursor::new(&image);
        let plan = plan(&mut file, image.len() as u64, &changes, offsets, |_| true).unwrap();
        let mut new = image.clone();
        let (expected, positions) = sample(&after);
        for (start, bytes) in &plan.writes {
            new[*start as usize..*start as usize + bytes.len()].copy_from_slice(bytes);
        }
        assert!(new == expected);
        for (i, &start) in starts.iter().enumerate() {
            if start >= *changes.first_key_value().unwrap().0 {
                assert_eq!(plan.moved(start), Some((positions[i], u64::from(after[i]))));
            } else {
                assert!(plan.moved(start).is_none());
            }
        }
    }
}

#[test]
fn reject_changed_references_unrecognized_sections_and_inexact_placements() {
    let (image, starts) = sample(&[10, 20, 30]);
    let at = (image.len() - 12) as u64;
    let try_it = |bytes: &[u8], start, len, field, target, allow| {
        let mut file = Cursor::new(bytes);
        let rows = [row(field, target)];
        let table = Encoded::parse(&rows).unwrap();
        let changes = BTreeMap::from([(start, body(len))]);
        plan(&mut file, bytes.len() as u64, &changes, table, |s| allow || s != b".debug_info").is_some()
    };
    assert!(try_it(&image, starts[1], 32, at, starts[0], true));
    assert!(!try_it(&image, starts[1], 32, at, starts[1], true));
    assert!(!try_it(&image, starts[1], 32, at, starts[2], true));
    assert!(!try_it(&image, starts[1], 32, starts[0], starts[0], true));
    assert!(!try_it(&image, starts[1], 32, at, starts[0], false));
    assert!(!try_it(&image, starts[1] + 1, 32, at, starts[0], true));
    assert!(!try_it(&image, starts[1], 131072, at, starts[0], true));
    for n in [0, 7, 9, starts[0] as usize, starts[2] as usize + 5, image.len() - 1] {
        assert!(!try_it(&image[..n], starts[1], 32, at, starts[0], true));
    }
    let mut broken = image.clone();
    broken[starts[0] as usize - 2] += 1;
    assert!(!try_it(&broken, starts[1], 32, at, starts[0], true));
}

#[test]
fn a_length_split_across_reads_can_skip_a_large_unchanged_body() {
    struct Count<'a> {
        file: Cursor<&'a [u8]>,
        read: usize,
    }
    impl std::io::Read for Count<'_> {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            let n = self.file.read(buf)?;
            self.read += n;
            Ok(n)
        }
    }
    impl std::io::Seek for Count<'_> {
        fn seek(&mut self, pos: std::io::SeekFrom) -> std::io::Result<u64> {
            self.file.seek(pos)
        }
    }

    // One count byte, three length bytes, then a body putting the next
    // length at the last byte of the first window.
    let mut lengths = [(128 << 10) - 5, 2 << 20, 127, 8];
    let (mut image, starts) = sample(&lengths);
    lengths[2] = 128;
    let (expected, positions) = sample(&lengths);
    let changes = BTreeMap::from([(starts[2], body(lengths[2]))]);
    let offsets = Encoded::parse(&[]).unwrap();
    let mut file = Count { file: Cursor::new(&image), read: 0 };
    let patch = plan(&mut file, image.len() as u64, &changes, offsets, |_| true).unwrap();
    assert!(file.read < 512 << 10);
    // Keep the following body at exactly the same address, but use a
    // noncanonical length across that boundary in the unchanged prefix.
    let mut broken = image.clone();
    let at = starts[1] as usize;
    broken[at - 4..at + 1].copy_from_slice(&bald_wasm_room::padded(lengths[1] - 1));
    assert!(plan(&mut Cursor::new(&broken), broken.len() as u64, &changes, offsets, |_| true).is_none());
    for (at, bytes) in &patch.writes {
        image[*at as usize..*at as usize + bytes.len()].copy_from_slice(bytes);
    }
    assert!(image == expected);
    assert_eq!(patch.moved(starts[1]), None);
    assert_eq!(patch.moved(starts[2]), Some((positions[2], 128)));
    assert_eq!(patch.moved(starts[3]), Some((positions[3], 8)));
}

#[test]
fn editing_before_a_window_boundary_preserves_all_later_bytes() {
    let offsets = Encoded::parse(&[]).unwrap();
    let mut lengths = [128, 31, 300_000, 70_000, 7];
    let (mut image, starts) = sample(&lengths);
    let mut replacement = BTreeMap::new();
    for (i, len) in [(0, 127), (1, 21), (4, 20)] {
        lengths[i] = len;
        replacement.insert(starts[i], body(len));
    }
    let mut file = Cursor::new(&image);
    let patch = plan(&mut file, image.len() as u64, &replacement, offsets, |_| true).unwrap();
    for (at, bytes) in patch.writes {
        image[at as usize..at as usize + bytes.len()].copy_from_slice(&bytes);
    }
    assert!(image == sample(&lengths).0);
}
