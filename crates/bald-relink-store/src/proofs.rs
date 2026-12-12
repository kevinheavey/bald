use super::{ByteOrder, ENTRY, FOOTER, LIMIT, Le};

// Only the reader and checksum primitive are modeled. Borrow the exact
// requested range instead of allocating a copy for every window.
#[derive(Default)]
struct File {
    bytes: &'static [u8],
    reads: usize,
    continued: bool,
    resume: Option<usize>,
}
type Vec<T> = &'static [T];
fn read_at(file: &mut File, start: usize, size: usize) -> Option<&'static [u8]> {
    file.bytes.get(start..start.checked_add(size)?)
}
// Compare all 16 seal bytes as a word to keep the unwind bound at
// one eight-candidate scan window (and the eight-byte magic check).
struct Seal(u128);
fn hash(index: &[u8]) -> Seal {
    Seal(u128::from_le_bytes([index[0]; 16]))
}
impl PartialEq<Seal> for &[u8] {
    fn eq(&self, seal: &Seal) -> bool {
        <[u8; 16]>::try_from(*self).ok().map(u128::from_le_bytes) == Some(seal.0)
    }
}

// The same overlap calculation, shortened so a cut in record two can
// move the preceding footer across either side of a window seam.
const SCAN_STEP: usize = 8;
include!("index.rs");

fn record(bytes: &mut [u8], tag: u8) {
    bytes[..16].copy_from_slice(&[tag; 16]);
    bytes[16..24].copy_from_slice(b"BRUSEDAT");
    bytes[24..32].copy_from_slice(&16u64.to_le_bytes());
    bytes[32..].copy_from_slice(&[tag; 16]);
}

// Independent bytewise search for either of the two complete wire records.
// This fixture has no payload and no other possible magic words.
fn backwards(bytes: &[u8]) -> usize {
    // Group candidate positions in eights to keep the unwind limit local.
    for group in (0..7).rev() {
        for low in (0..8).rev() {
            let start = group * 8 + low;
            if start + 48 <= bytes.len() && bytes[start + 16] == b'B' && bytes[start] == bytes[start + 47] {
                return start;
            }
        }
    }
    panic!("the first index is complete")
}

fn prefix(appended: usize, corrupt: bool) -> &'static [u8] {
    let mut image = [0u8; 96];
    record(&mut image[..48], 1);
    record(&mut image[48..], 2);
    if corrupt {
        image[95] ^= 1;
    }
    &Box::leak(Box::new(image))[..48 + appended]
}

// Summarize the footer decoder only for this exact two-record fixture.
// The proof below checks the summary on every candidate, including invalid
// magic or seal. Each use in the scan checks that it has the right slice.
fn candidate(file: &mut File, footer: &[u8], end: usize) -> Option<(Vec<u8>, usize)> {
    assert!(end >= 32 && end <= file.bytes.len());
    assert!(footer.len() == 32 && footer.as_ptr() == file.bytes[end - 32..].as_ptr());
    if end == 48 || (end == 96 && file.bytes[95] == 2) {
        Some((&file.bytes[end - 48..end - 32], end - 48))
    } else {
        None
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn every_scan_candidate_matches_the_footer_decoder() {
    let appended = kani::any_where(|n: &usize| *n <= 48);
    let corrupt = kani::any();
    let bytes = prefix(appended, corrupt);
    let mut file = File { bytes, ..File::default() };
    let end = kani::any_where(|n: &usize| *n >= 32 && *n <= bytes.len());
    let footer = &bytes[end - 32..end];
    let actual = index_at(&mut file, footer, end);
    let expected = candidate(&mut file, footer, end);
    assert!(actual.is_some() == expected.is_some());
    if let Some((index, start)) = actual {
        let (other, offset) = expected.unwrap();
        assert!(start == offset && index.len() == other.len() && index.as_ptr() == other.as_ptr());
    }
    kani::cover!(end == 48, "first complete footer");
    kani::cover!(end == 96 && corrupt, "damaged second footer");
    kani::cover!(end == 96 && !corrupt, "last complete footer");
}

// Cut at the next iteration of the outer loop. The summarized decoder
// above needs no I/O, so these are the tail probe, one full scan window
// and the start of the following window, respectively.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn one_window(file: &mut File, start: usize, size: usize) -> Option<&'static [u8]> {
    if file.reads == 2 {
        assert!(size == 39);
        file.resume = Some(start + size);
        return None;
    }
    assert!(size == if file.reads == 0 { 32 } else { 39 });
    assert!(start + size == file.bytes.len());
    file.reads += 1;
    file.bytes.get(start..start.checked_add(size)?)
}

// A continuation enters the loop without the initial fast-path probe.
// Force just that probe to miss, so even the exact seam (end == 48)
// is checked through the loop body as well as through the fast path.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn scan_candidate(file: &mut File, footer: &[u8], end: usize) -> Option<(Vec<u8>, usize)> {
    if file.continued && file.reads == 1 {
        return None;
    }
    candidate(file, footer, end)
}

#[kani::proof]
#[kani::stub(index_at, scan_candidate)]
#[kani::stub(read_at, one_window)]
#[kani::unwind(9)]
fn torn_append_selects_the_latest_sealed_record() {
    let appended = kani::any_where(|n: &usize| *n <= 48);
    let corrupt = kani::any();
    let bytes = prefix(appended, corrupt);
    let mut file = File { bytes, continued: kani::any(), ..File::default() };
    let answer = latest_index(&mut file, bytes.len());
    let expected = backwards(bytes);
    assert!(expected == if appended == 48 && !corrupt { 48 } else { 0 });
    if let Some(next) = file.resume {
        // Strong induction on length. A continuation strictly decreases
        // the prefix, retains the entire first record and cannot discard
        // the latest valid footer. The suffix cut is universally quantified,
        // so the next window is also covered by this same step.
        assert!(answer.is_none());
        assert!(next == bytes.len() - 8 && next >= 48);
        assert!(backwards(&bytes[..next]) == expected);
        kani::cover!(appended == 8 && next == 48, "first candidate in preceding window");
        kani::cover!(appended == 47, "one missing seal byte");
        kani::cover!(appended == 48 && corrupt, "bad seal");
        return;
    }
    assert!(answer.is_some());
    let (index, start) = answer.unwrap();
    assert!(start == expected);
    assert!(index.len() == 16);
    let witness = kani::any_where(|i: &usize| *i < 16);
    assert!(index[witness] == if start == 0 { 1 } else { 2 });
    kani::cover!(start == 48 && !file.continued, "complete append");
    kani::cover!(appended == 0 && file.continued && start == 0, "seam reached from longer prefix");
    kani::cover!(appended == 7 && start == 0, "last candidate in first window");
}
