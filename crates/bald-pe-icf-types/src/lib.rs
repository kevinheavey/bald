use bald_pe_write_types::InputSectionRef;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target<'a> {
    Candidate(u32, u32),
    Section(InputSectionRef, u32),
    Absolute(u64),
    Name(&'a [u8]),
}

impl Target<'_> {
    #[expect(clippy::wildcard_enum_match_arm)]
    pub fn refined(self, classes: &[u32]) -> Self {
        match self {
            Self::Candidate(node, value) => Self::Candidate(classes[node as usize], value),
            other => other,
        }
    }
}

pub struct Node<'a> {
    pub input: InputSectionRef,
    pub targets: std::ops::Range<usize>,
    pub children: Vec<Target<'a>>,
}

#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct CandidateId(u32);
impl CandidateId {
    pub const ABSENT: Self = Self(u32::MAX);
    /// The builder checks the total node count before assigning indices.
    pub fn from_index(index: usize) -> Self {
        debug_assert!(index < u32::MAX as usize);
        Self(index as u32)
    }
    pub fn get(self) -> Option<u32> {
        (self.0 != u32::MAX).then_some(self.0)
    }
}
pub struct Candidates<'a> {
    pub ids: Vec<Vec<CandidateId>>,
    pub nodes: Vec<Node<'a>>,
    pub classes: Vec<u32>,
    pub uniform_alignment: bool,
}
