//! Exact selector dependencies, encoded as canonical runs of stub addresses.
pub const WIDTH: usize = 16;
#[derive(Default)]
pub struct SelectorRefs(Vec<u8>);
impl SelectorRefs {
    pub fn from_values(values: impl Iterator<Item = u64>) -> Self {
        let mut values: Vec<_> = values.collect();
        values.sort_unstable();
        values.dedup();
        let mut bytes = Vec::new();
        let mut at = 0;
        while at < values.len() {
            let start = values[at];
            let stride = values.get(at + 1).and_then(|&next| u32::try_from(next - start).ok()).unwrap_or(0);
            let mut count = 1;
            while count < u32::MAX as usize
                && at + count < values.len()
                && values.get(at + count).copied() == start.checked_add(count as u64 * u64::from(stride))
            {
                count += 1;
            }
            bytes.extend_from_slice(&start.to_le_bytes());
            bytes.extend_from_slice(&(count as u32).to_le_bytes());
            bytes.extend_from_slice(&stride.to_le_bytes());
            at += count;
        }
        Self(bytes)
    }
    pub fn copy_from(runs: Runs<'_>) -> Self {
        Self(runs.encoded().to_vec())
    }
    pub fn encoded(&self) -> &[u8] {
        &self.0
    }
    pub fn len(&self) -> usize {
        self.0.len() / WIDTH
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn values(&self) -> impl Iterator<Item = u64> + '_ {
        values(self.0.as_chunks::<WIDTH>().0)
    }
}
/// Complete selector runs, each with a nonzero count and a representable last address.
///
/// ```compile_fail,E0308
/// use bald_macho_incr_slots_state::selector_refs::Runs;
/// let _ = Runs::values(&[0u8; 16]);
/// ```
#[derive(Clone, Copy, Default)]
pub struct Runs<'a>(&'a [[u8; WIDTH]]);

impl<'a> Runs<'a> {
    pub fn parse(bytes: &'a [u8]) -> Option<Self> {
        let (rows, tail) = bytes.as_chunks::<WIDTH>();
        (tail.is_empty()
            && rows.iter().all(|row| {
                let (start, count, stride) = run(row);
                count != 0 && start.checked_add(u64::from(count - 1) * u64::from(stride)).is_some()
            }))
        .then_some(Self(rows))
    }
    pub fn len(self) -> usize {
        self.0.len()
    }
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }
    pub fn rows(self, range: std::ops::Range<usize>) -> Self {
        Self(&self.0[range])
    }
    pub fn encoded(self) -> &'a [u8] {
        self.0.as_flattened()
    }
    pub fn values(self) -> impl Iterator<Item = u64> + 'a {
        values(self.0)
    }
}
fn run(row: &[u8; WIDTH]) -> (u64, u32, u32) {
    (
        u64::from_le_bytes(row[..8].try_into().unwrap()),
        u32::from_le_bytes(row[8..12].try_into().unwrap()),
        u32::from_le_bytes(row[12..16].try_into().unwrap()),
    )
}
fn values(rows: &[[u8; WIDTH]]) -> impl Iterator<Item = u64> + '_ {
    rows.iter().flat_map(|row| {
        let (start, count, stride) = run(row);
        (0..count).map(move |index| start + u64::from(index) * u64::from(stride))
    })
}

#[test]
fn runs_must_be_complete_nonempty_and_bounded() {
    let encoded = SelectorRefs::from_values([1, 3, 5].into_iter());
    assert!(Runs::parse(encoded.encoded()).is_some());
    assert_eq!(encoded.values().collect::<Vec<_>>(), [1, 3, 5]);
    for len in 1..WIDTH {
        assert!(Runs::parse(&encoded.encoded()[..len]).is_none());
    }
    let mut malformed = encoded.encoded().to_vec();
    malformed.push(0);
    assert!(Runs::parse(&malformed).is_none());
    malformed.pop();
    malformed[..8].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(Runs::parse(&malformed).is_none());
    malformed[8..12].copy_from_slice(&1u32.to_le_bytes());
    assert!(Runs::parse(&malformed).is_some());
    malformed[8..12].fill(0);
    assert!(Runs::parse(&malformed).is_none());
}
