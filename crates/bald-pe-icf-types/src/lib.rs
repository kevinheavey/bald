pub mod folds;
use bald_pe_write_types::InputSectionRef;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target<'a> {
    Candidate(u32, u32),
    Section(InputSectionRef, u32),
    Absolute(u64),
    Name(&'a [u8]),
}

impl Target<'_> {
    /// What a target is besides the class of the candidate it names.
    #[expect(clippy::wildcard_enum_match_arm)]
    pub fn fixed(self) -> Self {
        match self {
            Self::Candidate(_, value) => Self::Candidate(0, value),
            other => other,
        }
    }
}

pub struct Node {
    pub input: InputSectionRef,
    pub targets: std::ops::Range<usize>,
    /// Its associated sections, as a range of `Candidates::children`.
    pub children: std::ops::Range<u32>,
}

#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct CandidateId(u32);
impl CandidateId {
    pub const ABSENT: Self = Self(u32::MAX);
    /// The exclusive end may equal ABSENT, but it is never yielded.
    pub fn range(first: u32, end: u32) -> impl Iterator<Item = (usize, Self)> {
        (first..end).map(|index| (index as usize, Self(index)))
    }
    pub fn get(self) -> Option<u32> {
        (self.0 != u32::MAX).then_some(self.0)
    }
}
pub struct Candidates<'a> {
    pub ids: Vec<Vec<CandidateId>>,
    pub nodes: Vec<Node>,
    /// Each node's associated sections, by node.
    pub children: Vec<(u32, Target<'a>)>,
    pub classes: Vec<u32>,
    pub uniform_alignment: bool,
}

#[test]
fn largest_candidate_range_excludes_absence() {
    let mut ids = CandidateId::range(u32::MAX - 1, u32::MAX);
    assert_eq!(ids.next().unwrap().1.get(), Some(u32::MAX - 1));
    assert!(ids.next().is_none());
    assert_eq!(CandidateId::ABSENT.get(), None);
    assert_eq!(size_of::<CandidateId>(), 4);
}
