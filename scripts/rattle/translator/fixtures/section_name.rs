//! Exercise both directions of equality across the 16-byte field boundary.
use bald_macho_section_name::SectionName;

#[inline(never)]
fn same(a: &SectionName, b: &str) -> bool {
    a == b
}

fn observe(mut name: SectionName, b: &str) {
    let expected = name.as_str() == b;
    assert_eq!(same(&name, b), expected);
    assert_eq!(name == b, expected);
    assert_eq!(name == *b, expected);
    assert_eq!(name == b.to_owned(), expected);
    assert_eq!(b.to_owned() == name, expected);
    assert_eq!(b == name, expected);
    assert_eq!(*b == name, expected);
    assert_eq!(b == &name, expected);
    assert_eq!(&mut name == b, expected);
    assert_eq!(b == &mut name, expected);
    println!("{:?} {:?} {:?} {}", name.field(), name, b, expected);
}

fn main() {
    assert_eq!(std::mem::size_of::<SectionName>(), 16);
    let letters = "abcdefghijklmnopq";
    for i in 0..=16 {
        let name = SectionName::literal(&letters[..i]);
        for j in 0..=17 {
            observe(name, &letters[..j]);
        }
        let mut field = name.field();
        for j in 0..16 {
            field[j] = 0xff;
            println!("{} {} {:?}", i, j, SectionName::from_field(&field));
            field[j] = name.field()[j];
        }
    }
    for s in ["éééééééé", "é", "__TEXT", ""] {
        let name = SectionName::literal(s);
        for t in [s, "a\0b", "ééééééééé", "__text"] {
            observe(name, t);
        }
    }
}
