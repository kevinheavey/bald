//! Exact selector dependencies, encoded as canonical runs of stub addresses.
pub const WIDTH: usize = 16;
#[derive(Default)]
pub struct SelectorRefs(Vec<u8>);
impl SelectorRefs {
    pub fn from_values(values: impl Iterator<Item = u64>) -> Self {
        let mut values: Vec<_> = values.collect();
        values.sort_unstable();
        values.dedup();
        Self::from_increasing(&values)
    }
    fn from_increasing(values: &[u64]) -> Self {
        let mut bytes = Vec::new();
        let mut at = 0;
        while at < values.len() {
            let (count, stride) = first_run(&values[at..]);
            bytes.extend_from_slice(&values[at].to_le_bytes());
            bytes.extend_from_slice(&count.to_le_bytes());
            bytes.extend_from_slice(&stride.to_le_bytes());
            at += count as usize;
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
        (tail.is_empty() && rows.iter().all(is_complete)).then_some(Self(rows))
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
/// How many of the increasing `values` have one stride from the start, and that stride.
fn first_run(values: &[u64]) -> (u32, u32) {
    let start = values[0];
    let stride = match values.get(1) {
        Some(&next) => u32::try_from(next - start).unwrap_or(0),
        None => 0,
    };
    let mut count = 1;
    while count < u32::MAX
        && (count as usize) < values.len()
        && start.checked_add(u64::from(count) * u64::from(stride)) == Some(values[count as usize])
    {
        count += 1;
    }
    (count, stride)
}
fn is_complete(row: &[u8; WIDTH]) -> bool {
    let (start, count, stride) = run(row);
    count != 0 && start.checked_add(u64::from(count - 1) * u64::from(stride)).is_some()
}
fn run(row: &[u8; WIDTH]) -> (u64, u32, u32) {
    (
        u64::from_le_bytes(row[..8].try_into().unwrap()),
        u32::from_le_bytes(row[8..12].try_into().unwrap()),
        u32::from_le_bytes(row[12..16].try_into().unwrap()),
    )
}
fn values(rows: &[[u8; WIDTH]]) -> impl Iterator<Item = u64> + '_ {
    Values { rows, row: 0, index: 0 }
}
/// The addresses of the runs from value `index` of `rows[row]` on.
struct Values<'a> {
    rows: &'a [[u8; WIDTH]],
    row: usize,
    index: u32,
}
impl Iterator for Values<'_> {
    type Item = u64;
    #[inline]
    fn next(&mut self) -> Option<u64> {
        while self.row < self.rows.len() {
            let (start, count, stride) = run(&self.rows[self.row]);
            if self.index < count {
                let value = start + u64::from(self.index) * u64::from(stride);
                self.index += 1;
                return Some(value);
            }
            self.row += 1;
            self.index = 0;
        }
        None
    }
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
