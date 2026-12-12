// Four unaliased input names with no thin-member override. Supplying
// the two parsed components keeps filesystem and path parsing separate.
#[derive(Clone, Copy)]
struct Source<'a> {
    archive: &'a u8,
    member: Option<&'a u8>,
    key: (usize, usize),
}
impl Source<'_> {
    fn buffer_key(self) -> (usize, usize) {
        self.key
    }
    fn with_native_parts<R>(self, f: impl FnOnce(&[u8], Option<&[u8]>) -> R) -> R {
        f(std::slice::from_ref(self.archive), self.member.map(std::slice::from_ref))
    }
    fn with_gnu_selector_parts<R>(self, f: impl FnOnce(&[u8], Option<&[u8]>) -> R) -> R {
        self.with_native_parts(f)
    }
}

// Only the literals from the selector table and the prefix a* occur.
enum Pattern {
    Empty,
    A,
    B,
    Z,
    Leading,
    Trailing,
    AA,
    AB,
    Prefix,
    #[allow(dead_code)]
    Any,
}
impl Pattern {
    fn is_wildcard(&self) -> bool {
        matches!(self, Self::Prefix | Self::Any)
    }
    fn exact_name(&self) -> Option<&[u8]> {
        Some(match self {
            Self::Empty => b"",
            Self::A => b"a",
            Self::B => b"b",
            Self::Z => b"z",
            Self::Leading => b":a",
            Self::Trailing => b"a:",
            Self::AA => b"a:a",
            Self::AB => b"a:b",
            Self::Any | Self::Prefix => return None,
        })
    }
    fn matches(&self, bytes: &[u8]) -> bool {
        match self {
            Self::Prefix => bytes.first() == Some(&b'a'),
            Self::Any => true,
            _ => {
                // Literal components always receive a single basename.
                // LLD handles exact joined names in matches_parts.
                assert!(bytes.len() == 1);
                let exact = self.exact_name().unwrap();
                exact.len() == 1 && exact[0] == bytes[0]
            }
        }
    }
}
struct LldPattern {
    pattern: Pattern,
    kind: u8,
}
// Scopes below belong to the enclosing section. None of the individual
// alternatives in the table contains a nested scope.
struct Nested;
impl Nested {
    fn is_any(&self) -> bool {
        unreachable!()
    }
    fn matches_for<const EXCLUDE: bool>(&self, _: Source<'_>) -> bool {
        unreachable!()
    }
}
enum FilePattern {
    Name(Pattern),
    Lld(LldPattern),
    Archive((Pattern, Pattern)),
    #[allow(dead_code)]
    Scoped((Nested, ())),
    Registered(((), &'static [(usize, usize)])),
}
struct ScopedExclusions {
    sections: [(usize, [FilePattern; 2]); 1],
}
include!("matches.rs");
include!("lld_match.rs");

// Parsed shapes corresponding to tests/selector_masks.rs. Only LLD
// normal selectors interpret a leading or trailing colon specially.
fn parsed(slot: u8, lld: bool, excluding: bool) -> FilePattern {
    use Pattern::{A, AA, AB, B, Empty, Leading, Prefix, Trailing};
    if slot == 7 {
        return FilePattern::Registered(((), &[]));
    }
    if lld {
        let (pattern, kind) = match slot {
            0 => (A, 0),
            1 => (B, 0),
            2 if excluding => (Leading, 0),
            2 => (A, 2),
            3 if excluding => (Trailing, 0),
            3 => (A, 1),
            4 => (AA, 0),
            5 => (AB, 0),
            6 => (Prefix, 0),
            _ => unreachable!(),
        };
        return FilePattern::Lld(LldPattern { pattern, kind });
    }
    match slot {
        0 => FilePattern::Name(A),
        1 => FilePattern::Name(B),
        2 => FilePattern::Archive((Empty, A)),
        3 => FilePattern::Archive((A, Empty)),
        4 => FilePattern::Archive((A, A)),
        5 => FilePattern::Archive((A, B)),
        6 => FilePattern::Name(Prefix),
        _ => unreachable!(),
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn file_selector_and_scoped_exclusion_masks() {
    let (lld, excluding) = kani::any::<(bool, bool)>();
    let i = usize::from(kani::any::<u8>() & 3);
    let file = Source {
        archive: if i == 3 { &b'b' } else { &b'a' },
        member: match i {
            0 => None,
            2 => Some(&b'b'),
            _ => Some(&b'a'),
        },
        key: kani::any(),
    };
    // Bits 0 to 3 select a, a(a), a(b), b(a) respectively. Each
    // dialect has a normal and an EXCLUDE_FILE mask per selector.
    let slot = kani::any::<u8>() & 7;
    let (gnu, llvm) = match slot {
        0 => ((15, 15), (1, 1)), // a
        1 => ((12, 12), (0, 0)), // b
        2 => ((1, 1), (1, 0)),   // :a
        3 => ((6, 6), (6, 0)),   // a:
        4 => ((2, 2), (2, 2)),   // a:a
        5 => ((4, 4), (4, 4)),   // a:b
        6 => ((11, 15), (7, 7)), // a*
        _ => ((0, 0), (0, 0)),   // unbound
    };
    let (select, exclude) = if lld { llvm } else { gnu };
    let bit = 1 << i;
    let pattern = parsed(slot, lld, excluding);
    if excluding {
        let miss = if lld {
            FilePattern::Lld(LldPattern { pattern: Pattern::Z, kind: 0 })
        } else {
            FilePattern::Name(Pattern::Z)
        };
        let alternatives = [miss, pattern];
        let scopes = ScopedExclusions { sections: [(1, alternatives)] };
        let kept = scopes.section_matches(1, file);
        assert!(kept == (exclude & bit == 0));
        assert!(scopes.section_matches(0, file));
        kani::cover!(!kept && slot == 4 && i == 1, "second exclusion matches joined name");
        kani::cover!(!kept && slot == 6 && i == 2, "prefix exclusion matches archive");
        kani::cover!(lld && kept && slot == 3 && i == 2, "LLD trailing colon is literal");
        kani::cover!(!lld && !kept && slot == 3 && i == 2, "GNU trailing colon excludes all members");
    } else {
        let selected = pattern.matches(file);
        assert!(selected == (select & bit != 0));
        kani::cover!(slot > 6 && !selected && i == 0, "registration with no sources");
        kani::cover!(selected && i == 2 && slot == 3, "archive selector");
        kani::cover!(!lld && !selected && i == 2 && slot == 6, "GNU prefix skips archive");
        kani::cover!(lld && selected && i == 2 && slot == 6, "LLD prefix sees joined name");
    }
}
