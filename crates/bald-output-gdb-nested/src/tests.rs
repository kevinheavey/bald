use super::*;

const STRING: u8 = 0x08;
const DATA1: u8 = 0x0b;
const FLAG_PRESENT: u8 = 0x19;
const REF4: u8 = 0x13;
const NAME: u8 = 0x03;

/// An abbreviation: tag, whether it has children, and its attributes.
type Abbrev = (u8, bool, &'static [(u8, u8)]);

/// Abbreviations by code, from 1.
const ABBREVS: &[Abbrev] = &[
    (0x11, true, &[(0x25, STRING), (0x13, DATA1)]), // 1: unit, producer, language
    (0x02, true, &[(NAME, STRING)]),                // 2: class with members
    (0x13, false, &[(NAME, STRING)]),               // 3: structure
    (0x39, true, &[(NAME, STRING)]),                // 4: namespace
    (0x16, false, &[(NAME, STRING)]),               // 5: typedef
    (0x04, true, &[(NAME, STRING)]),                // 6: enumeration
    (0x28, false, &[(NAME, STRING)]),               // 7: enumerator
    (0x13, false, &[(NAME, STRING), (0x3c, FLAG_PRESENT)]), // 8: declaration
    (0x13, false, &[(0x47, REF4)]),                 // 9: specification
    (0x2e, true, &[(NAME, STRING)]),                // 10: subprogram
    (0x39, true, &[]),                              // 11: anonymous namespace
];

fn abbrev() -> Vec<u8> {
    let mut out = Vec::new();
    for (code, (tag, children, attrs)) in ABBREVS.iter().enumerate() {
        out.extend([code as u8 + 1, *tag, u8::from(*children)]);
        for (name, form) in *attrs {
            out.extend([*name, *form]);
        }
        out.extend([0, 0]);
    }
    out.push(0);
    out
}

/// A DWARF 4 compilation unit under construction.
struct Info {
    bytes: Vec<u8>,
}

impl Info {
    fn new(producer: &str, language: u8) -> Self {
        let mut bytes = vec![0; 4];
        bytes.extend(4u16.to_le_bytes());
        bytes.extend(0u32.to_le_bytes());
        bytes.push(8);
        bytes.push(1);
        bytes.extend(producer.as_bytes());
        bytes.push(0);
        bytes.push(language);
        Self { bytes }
    }
    /// Add a DIE and return its unit offset.
    fn die(&mut self, code: u8, name: &str) -> u32 {
        let offset = self.bytes.len() as u32;
        self.bytes.push(code);
        if !name.is_empty() {
            self.bytes.extend(name.as_bytes());
            self.bytes.push(0);
        }
        offset
    }
    fn end(&mut self) {
        self.bytes.push(0);
    }
    fn finish(mut self) -> Vec<u8> {
        self.end();
        let length = self.bytes.len() as u32 - 4;
        self.bytes[..4].copy_from_slice(&length.to_le_bytes());
        self.bytes
    }
}

fn decode(contribution: &Contribution) -> Vec<(String, u8)> {
    let bytes = &contribution.types;
    let mut at = 4 + 8 + 2 + 8 + 8;
    let mut out = Vec::new();
    loop {
        let die = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        at += 8;
        if die == 0 {
            break;
        }
        let flags = bytes[at];
        let end = at + 1 + bytes[at + 1..].iter().position(|&b| b == 0).unwrap();
        out.push((String::from_utf8(bytes[at + 1..end].to_vec()).unwrap(), flags));
        at = end + 1;
    }
    assert_eq!(at, bytes.len());
    assert_eq!(u64::from_le_bytes(bytes[4..12].try_into().unwrap()) as usize, bytes.len() - 12);
    out
}

fn discover_in(info: &[u8]) -> Vec<Contribution> {
    let abbrev = abbrev();
    let sections = DebugSections { info, abbrev: &abbrev, ..DebugSections::default() };
    bald_test_support_par::par(|par| discover(par, &sections, &Strings::default())).unwrap()
}

fn program(producer: &str, language: u8) -> Vec<u8> {
    let mut info = Info::new(producer, language);
    info.die(4, "ns");
    info.die(2, "Outer");
    info.die(2, "Inner");
    info.die(3, "Deep");
    info.end();
    info.die(5, "T");
    info.die(6, "E");
    info.die(7, "A");
    info.end();
    let later = info.die(8, "Later");
    info.end(); // Outer
    info.die(9, "");
    info.bytes.extend(later.to_le_bytes());
    info.die(3, "Top"); // GCC already lists namespace-scoped types.
    info.end(); // ns
    info.die(11, "");
    info.die(2, "Anon");
    info.die(3, "In");
    info.end();
    info.end();
    info.die(10, "f");
    info.die(2, "Local"); // Function-local types are not global names.
    info.die(3, "LI");
    info.end();
    info.end();
    info.finish()
}

#[test]
fn names_class_nested_types_as_gdb_add_index_does() {
    let info = program("GNU C++17 13.3.0", 0x04);
    let found = discover_in(&info);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].unit_offset, 0);
    let names = decode(&found[0]);
    let expected = [
        ("ns::Outer::Inner", 0x10),
        ("ns::Outer::Inner::Deep", 0x10),
        ("ns::Outer::T", 0x90),
        ("ns::Outer::E", 0x10),
        ("ns::Outer::A", 0x20),
        ("ns::Outer::Later", 0x10),
        ("(anonymous namespace)::Anon::In", 0x10),
    ];
    let expected: Vec<_> = expected.iter().map(|(name, flags)| ((*name).to_owned(), *flags)).collect();
    assert_eq!(names, expected);
}

#[test]
fn leaves_other_producers_and_languages_alone() {
    assert!(discover_in(&program("clang version 18", 0x04)).is_empty());
    assert!(discover_in(&program("GNU C17 13.3.0", 0x0c)).is_empty());
    let mut flat = Info::new("GNU C++17 13.3.0", 0x04);
    flat.die(3, "Top");
    assert!(discover_in(&flat.finish()).is_empty());
}

#[test]
fn unreadable_units_contribute_nothing() {
    let mut info = program("GNU C++17 13.3.0", 0x04);
    // A second unit whose DIE uses an undefined abbreviation.
    let mut broken = Info::new("GNU C++17 13.3.0", 0x04);
    broken.die(2, "Outer");
    broken.die(60, "");
    info.extend(broken.finish());
    let found = discover_in(&info);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].unit_offset, 0);
}
