//! Records that are copied out of lists, or looked at in one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    align: u64,
    entsize: u64,
    addr: u64,
    link: u64,
    info: u64,
}

pub struct Elf<'a> {
    data: &'a [u8],
    sections: Vec<Section>,
}

pub struct Object<'a> {
    elf: Elf<'a>,
}

impl Section {
    fn bytes(self, data: &[u8]) -> Option<&[u8]> {
        if self.kind == 8 {
            return Some(&[]);
        }
        data.get(self.offset as usize..(self.offset + self.size) as usize)
    }
}

impl<'a> Elf<'a> {
    fn bytes(&self, index: usize) -> Option<&'a [u8]> {
        self.sections.get(index)?.bytes(self.data)
    }

    fn total(&self, index: usize) -> usize {
        let table = self.bytes(index).unwrap_or_default();
        table.iter().map(|&b| usize::from(b)).sum()
    }

    fn rows(&self, index: usize) -> Option<Vec<u16>> {
        let table = self.bytes(index)?;
        Some(table.as_chunks::<2>().0.iter().map(|row| u16::from_le_bytes(*row)).collect())
    }
}

impl Object<'_> {
    fn ordered(&self, index: usize) -> bool {
        let section = self.elf.sections[index];
        matches!(section.kind, 14..=16) || section.kind == 7 && section.flags & 2 != 0
    }

    fn root(&self, index: usize) -> bool {
        let section = self.elf.sections[index];
        section.flags & 1 != 0 || self.ordered(index) || section.kind == 7
    }
}

fn section(kind: u32, flags: u64, offset: u64) -> Section {
    Section { name: 0, kind, flags, offset, size: 4, align: 1, entsize: 0, addr: 0, link: 0, info: 0 }
}

#[test]
fn rows() {
    let data = [1, 2, 3, 4, 5, 6, 7, 8];
    let sections = vec![section(1, 0, 0), section(8, 1, 0), section(7, 2, 4), section(14, 0, 6), section(7, 0, 0)];
    let object = Object { elf: Elf { data: &data, sections } };
    let totals: Vec<_> = (0..6).map(|i| object.elf.total(i)).collect();
    assert_eq!(totals, [10, 0, 26, 0, 10, 0]);
    assert_eq!(object.elf.rows(0), Some(vec![0x0201, 0x0403]));
    assert_eq!((object.elf.rows(1), object.elf.rows(3)), (Some(vec![]), None));
    let kept: Vec<_> = (0..5).map(|i| (object.ordered(i), object.root(i))).collect();
    assert_eq!(kept, [(false, false), (false, true), (true, true), (true, true), (false, true)]);
}

struct Kind {
    section: u32,
    name: &'static [u8],
}

const KINDS: [Kind; 2] = [Kind { section: 14, name: b".init" }, Kind { section: 15, name: b".fini" }];

fn extent(elf: &Elf<'_>, which: usize) -> Result<u64, String> {
    let kind = &KINDS[which];
    let name = String::from_utf8_lossy(kind.name);
    let mut sections = elf.sections.iter().enumerate().filter(|(_, section)| section.kind == kind.section);
    let (Some((index, section)), None) = (sections.next(), sections.next()) else {
        return Err(format!("no one {name}"));
    };
    if index > 3 { Err(format!("{name} at {index}")) } else { Ok(section.offset) }
}

#[test]
fn from_a_constant() {
    let sections = vec![section(1, 0, 0), section(14, 1, 9), section(7, 2, 4)];
    let mut elf = Elf { data: &[], sections };
    assert_eq!(extent(&elf, 0), Ok(9));
    assert_eq!(extent(&elf, 1), Err("no one .fini".into()));
    elf.sections.extend([section(1, 0, 0), section(15, 0, 0)]);
    assert_eq!(extent(&elf, 1), Err(".fini at 4".into()));
}

struct Stay {
    at: u64,
    owner: (usize, usize),
}

struct Part {
    old: u64,
    owner: Option<(usize, usize)>,
}

fn stays(sizes: Vec<u64>, stay: Vec<Stay>) -> Vec<Part> {
    let mut parts = Vec::new();
    let mut at = 0;
    for size in sizes {
        match stay.iter().find(|stay| stay.at == at) {
            Some(stay) => parts.push(Part { old: at, owner: Some(stay.owner) }),
            None if size == 1 => {}
            None => parts.push(Part { old: at, owner: None }),
        }
        at += size;
    }
    parts.sort_by_key(|part| part.owner);
    parts
}

fn parts() -> Vec<Part> {
    stays(vec![4, 1, 2, 3], vec![Stay { at: 5, owner: (2, 7) }, Stay { at: 0, owner: (3, 1) }])
}

fn olds(parts: &[Part]) -> Vec<u64> {
    parts.iter().map(|part| part.old).collect()
}

#[test]
fn pairs_in_options() {
    assert_eq!(olds(&parts()), [7, 5, 0]);
    let owners: Vec<_> = parts().iter().map(|part| part.owner).collect();
    assert_eq!(owners, [None, Some((2, 7)), Some((3, 1))]);
}

struct Source<'a> {
    recorded: &'a dyn Fn(usize) -> Result<Vec<u64>, String>,
    several: bool,
}

fn asked(source: Option<&Source<'_>>, which: usize) -> Result<Vec<u64>, String> {
    let mut all = Vec::new();
    for i in 0..which {
        let source = source.ok_or("nothing is recorded")?;
        if !source.several {
            return Err("only one".into());
        }
        all.extend((source.recorded)(i)?);
    }
    Ok(all)
}

#[test]
fn a_function_in_a_struct() {
    let limit = 2;
    let recorded = |i: usize| if i < limit { Ok(vec![i as u64; i + 1]) } else { Err(format!("{i} is too much")) };
    let mut source = Source { recorded: &recorded, several: true };
    assert_eq!(asked(Some(&source), 2), Ok(vec![0, 1, 1]));
    assert_eq!(asked(Some(&source), 3), Err("2 is too much".into()));
    assert_eq!(asked(None, 1), Err("nothing is recorded".into()));
    assert_eq!(asked(None, 0), Ok(vec![]));
    source.several = false;
    assert_eq!(asked(Some(&source), 1), Err("only one".into()));
}

type Resolver<'a> = Box<dyn Fn(&str) -> Option<u32> + 'a>;

/// Something that may be told later how to find more names.
struct Known<'a> {
    names: Vec<(&'a str, u32)>,
    more: Option<Resolver<'a>>,
}

impl<'a> Known<'a> {
    fn parse(text: &'a str) -> Result<Self, String> {
        let mut names = Vec::new();
        for (i, word) in text.split(' ').enumerate() {
            if word.is_empty() {
                return Err(format!("word {i} is empty"));
            }
            names.push((word, i as u32));
        }
        Ok(Self { names, more: None })
    }

    fn find(&self, name: &str) -> Option<u32> {
        let own = self.names.iter().find(|known| known.0 == name).map(|known| known.1);
        own.or_else(|| self.more.as_ref().and_then(|more| more(name)))
    }
}

#[test]
fn without_a_function() {
    let known = Known::parse("a bc d").unwrap();
    assert_eq!((known.find("bc"), known.find("x")), (Some(1), None));
    assert_eq!(Known::parse("a  b").err().unwrap(), "word 1 is empty");
}

#[test]
fn with_one_later() {
    let mut known = Known::parse("a bc d").unwrap();
    known.names.push(("e", 9));
    let base = 40;
    known.more = Some(Box::new(move |name| name.strip_prefix('x').map(|rest| base + rest.len() as u32)));
    assert_eq!((known.find("e"), known.find("xyz"), known.find("yz")), (Some(9), Some(42), None));
}

#[test]
fn used_at_once() {
    assert_eq!(Known::parse("a bc d").unwrap().find("d"), Some(2));
}

#[test]
fn five_parts() {
    let (row, other) = (&KINDS[0], (1u8, 2u16));
    let same = (other.0, other.1, row.name.len(), 4u64, 5u8) == (1, 2, row.name.len(), 4, 5);
    assert!(same && (1u8, 2u16, 3u32, 4u64, other.1) != (1, 2, 3, 4, 5));
}

#[test]
fn pairs_of_atomics() {
    use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
    let mut counts: Vec<[AtomicU32; 2]> = (1..4).map(|i| [AtomicU32::new(i), AtomicU32::new(10 * i)]).collect();
    for [left, right] in &mut counts {
        *right.get_mut() -= *left.get_mut();
    }
    let both: Vec<u32> = counts
        .iter()
        .map(|count| {
            let [left, right] = count.each_ref().map(|half| half.load(Relaxed));
            left * 100 + right
        })
        .collect();
    assert_eq!(both, [109, 218, 327]);
}

#[test]
fn sums_of_floats() {
    let none: [f32; 0] = [];
    assert_eq!(none.iter().sum::<f32>().to_bits(), (-0.0f32).to_bits());
    assert_eq!([0.1f64, 0.2, 0.3].iter().sum::<f64>().to_bits(), (0.1f64 + 0.2 + 0.3).to_bits());
    assert!([1.5f32, -2.0].into_iter().product::<f32>() == -3.0);
}

#[test]
fn as_c_computes_it() {
    let bits: Vec<u64> = (1..40).map(|i| (i as f64).powf(0.3).to_bits() ^ (i as f64).log2().to_bits()).collect();
    assert_eq!(bits.iter().fold(0u64, |a, b| a.rotate_left(5) ^ b), 1657957048413722952);
}

#[test]
fn order_of_floats() {
    let mut list = [1.5f32, f32::NAN, -0.0, 0.0, f32::NEG_INFINITY, -1.5, -f32::NAN, f32::INFINITY];
    list.sort_by(|a, b| b.total_cmp(a));
    let bits = list.map(f32::to_bits);
    assert_eq!(bits, [0x7fc0_0000, 0x7f80_0000, 0x3fc0_0000, 0, 0x8000_0000, 0xbfc0_0000, 0xff80_0000, 0xffc0_0000]);
    assert!((-0.0f64).abs().to_bits() == 0 && (-2.5f32).abs() == 2.5);
}

/// Ordered by hand, the largest first.
#[derive(Clone, Copy)]
struct Place(i64, usize);

impl PartialEq for Place {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == std::cmp::Ordering::Equal
    }
}
impl Eq for Place {}
impl PartialOrd for Place {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Place {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        other.0.cmp(&self.0).then(self.1.cmp(&other.1))
    }
}

#[test]
fn a_tree_with_an_order_of_its_own() {
    let mut set: std::collections::BTreeSet<Place> = [Place(1, 2), Place(5, 0), Place(1, 1)].into_iter().collect();
    assert!(set.insert(Place(3, 3)) && !set.insert(Place(5, 0)) && set.remove(&Place(1, 1)));
    let mut seen = Vec::new();
    while let Some(place) = set.pop_first() {
        seen.push((place.0, place.1));
    }
    assert_eq!(seen, [(5, 0), (3, 3), (1, 2)]);
}

struct Link {
    src: usize,
    at: (usize, usize),
}

impl Link {
    fn at(&mut self, chain: usize) -> &mut usize {
        if self.src == chain { &mut self.at.0 } else { &mut self.at.1 }
    }
}

#[test]
fn one_of_two_numbers() {
    let mut links = vec![Link { src: 1, at: (10, 20) }, Link { src: 2, at: (30, 40) }];
    let mut i = 0;
    *links[i].at(1) = 11;
    *links[i].at(7) += 5;
    i += 1;
    let old = *links[i].at(7);
    *links[i].at(2) += old + i;
    assert_eq!((links[0].at, links[1].at), ((11, 25), (71, 40)));
}

#[test]
fn many_cells() {
    use std::cell::Cell;
    let cells: [Cell<Option<f64>>; 20] = [const { Cell::new(None) }; 20];
    cells[3].set(Some(2.5));
    assert!(cells.iter().filter(|c| c.get().is_some()).count() == 1 && cells[3].get().is_some_and(|x| x == 2.5));
    let odd = f64::from_bits(0xfff8_0000_0000_1234);
    assert!(odd.is_nan() && odd.to_bits() == 0xfff8_0000_0000_1234 && f32::from_bits(0x4020_0000) == 2.5);
}

fn doubled(xs: &mut [u32]) {
    xs.iter_mut().for_each(|x| *x *= 2);
}
fn reversed(xs: &mut [u32]) {
    xs.reverse();
}

#[test]
fn one_of_two_functions() {
    for (kind, seen) in [(0, [2, 4, 6, 8, 10]), (1, [2, 1, 4, 3, 5]), (2, [1, 2, 3, 4, 5])] {
        let mut xs = [1, 2, 3, 4, 5];
        let run = match kind {
            0 => doubled,
            1 => reversed,
            _ => {
                assert_eq!(xs, seen);
                continue;
            }
        };
        xs.chunks_mut(2).for_each(run);
        assert_eq!(xs, seen);
        run(&mut xs[..0]);
    }
}

fn joined(first: &[u8], second: &[u8]) -> Vec<u8> {
    [first, second].concat()
}

#[test]
fn literals_of_two_lengths() {
    for dot in [false, true] {
        let text = joined(if dot { b"." } else { b"" }, if dot { b"ab" } else { b"cde" });
        assert_eq!(text, if dot { b".ab" } else { b"cde" });
    }
}

#[test]
fn least_and_greatest_that_move() {
    let words = ["pear", "fig", "apple", "kiwi", "nut"];
    let owned = || words.iter().map(|w| (w.len(), w.to_string()));
    assert_eq!(owned().max(), Some((5, "apple".to_owned())));
    assert_eq!(owned().filter(|w| w.0 < 5).min(), Some((3, "fig".to_owned())));
    assert_eq!(owned().min_by_key(|w| w.0).unwrap().1, "fig");
    assert_eq!(owned().filter(|w| w.0 < 5).max_by_key(|(n, _)| *n).unwrap().1, "kiwi");
    assert_eq!(owned().max_by(|a, b| b.1.cmp(&a.1)).unwrap().1, "apple");
    assert_eq!(owned().skip(5).min(), None);
}
