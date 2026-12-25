pub mod edges;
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
    /// Append what a target is besides the class of the candidate it names:
    /// different ones append different bytes, of which none begin others.
    pub fn describe(self, out: &mut Vec<u8>) {
        let mut words = |kind: u32, words: [u32; 3]| {
            [kind, words[0], words[1], words[2]].iter().for_each(|word| out.extend_from_slice(&word.to_le_bytes()));
        };
        match self {
            Self::Candidate(_, value) => words(0, [value, 0, 0]),
            Self::Section(input, value) => {
                words(1, [input.object().index() as u32, input.section().index() as u32, value]);
            }
            Self::Absolute(value) => words(2, [value as u32, (value >> 32) as u32, 0]),
            Self::Name(name) => {
                words(3, [name.len() as u32, 0, 0]);
                out.extend_from_slice(name);
            }
        }
    }
}

pub struct Node {
    pub input: InputSectionRef,
    /// Its associated sections, as a range of the children of all nodes.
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
pub struct Candidates {
    pub ids: Vec<Vec<CandidateId>>,
    pub nodes: Vec<Node>,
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

#[test]
fn targets_describe_themselves_apart() {
    let input = InputSectionRef::from_indices_unchecked;
    let targets = [
        Target::Candidate(1, 7),
        Target::Candidate(1, 8),
        Target::Section(input(0, 0), 7),
        Target::Section(input(0, 7), 0),
        Target::Section(input(7, 0), 0),
        Target::Absolute(7),
        Target::Absolute(7 << 32),
        Target::Name(b""),
        Target::Name(b"a"),
        Target::Name(b"b"),
        Target::Name(b"ab"),
    ];
    let describe = |target: Target<'_>| {
        let mut out = Vec::new();
        target.describe(&mut out);
        out
    };
    for (at, &a) in targets.iter().enumerate() {
        for &b in &targets[..at] {
            assert!(!describe(a).starts_with(&describe(b)) && !describe(b).starts_with(&describe(a)), "{a:?} {b:?}");
        }
    }
    // The class of a candidate is told apart in the rounds.
    assert_eq!(describe(Target::Candidate(1, 7)), describe(Target::Candidate(2, 7)));
}
