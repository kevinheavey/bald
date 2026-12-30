use bald_macho_archive_tentative::line::Line;
use bald_macho_archive_tentative::{ROUNDS, load_overrides};
use bald_macho_driver_archive::extract_archive_members_in;
use bald_macho_input::parse_bytes;
use bald_macho_load_types::ArchiveMember;
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
enum Kind {
    Undefined,
    Common,
    Absolute,
    Code,
    Data,
}

/// An arm64 object with a code and a data section, and external symbols.
fn object(symbols: &[(String, Kind)]) -> Vec<u8> {
    const SEGMENT: u32 = 72 + 2 * 80;
    let mut bytes = Vec::new();
    let mut words = |words: &[u32]| words.iter().for_each(|word| bytes.extend_from_slice(&word.to_le_bytes()));
    let data = 32 + SEGMENT + 24;
    let table = data + 8;
    let strings: String = symbols.iter().map(|(name, _)| format!("\0{name}")).collect::<String>() + "\0";
    words(&[0xfeedfacf, 0x0100000c, 0, 1, 2, SEGMENT + 24, 0, 0]);
    words(&[0x19, SEGMENT, 0, 0, 0, 0, 0, 0, 8, 0, data, 0, 8, 0, 7, 7, 2, 0]);
    for (name, segment, address, flags) in [("__text", "__TEXT", 0, 0x80000400), ("__data", "__DATA", 4, 0)] {
        for text in [name, segment] {
            let mut padded = [0; 16];
            padded[..text.len()].copy_from_slice(text.as_bytes());
            words(&padded.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect::<Vec<_>>());
        }
        words(&[address, 0, 4, 0, data + address, 0, 0, 0, flags, 0, 0, 0]);
    }
    words(&[2, 24, table, symbols.len() as u32, table + 16 * symbols.len() as u32, strings.len() as u32, 0, 0]);
    let mut offset = 1;
    for (name, kind) in symbols {
        let (kind, section, value) = match kind {
            Kind::Undefined => (1, 0, 0),
            Kind::Common => (1, 0, 8),
            Kind::Absolute => (3, 0, 5),
            Kind::Code => (15, 1, 0),
            Kind::Data => (15, 2, 4),
        };
        words(&[offset, kind | section << 8, value, 0]);
        offset += name.len() as u32 + 1;
    }
    bytes.extend_from_slice(strings.as_bytes());
    bytes
}

/// The names and places of the objects, and the members left.
type Loaded = (Vec<(String, u32)>, Vec<String>);

/// Load what `objects[0]` needs of the other objects, named after their
/// archives, indexing the members after `wait` rounds.
fn load(inputs: &[(String, Vec<u8>)], lazy: bool, interleaved: bool, wait: usize) -> Loaded {
    let (main, archives) = inputs.split_first().unwrap();
    let mut objects = vec![parse_bytes(main.0.clone(), &main.1).unwrap()];
    let members = archives.iter().map(|(name, bytes)| match lazy {
        true => ArchiveMember::scan(name.clone(), bytes).unwrap(),
        false => ArchiveMember::Parsed(parse_bytes(name.clone(), bytes).unwrap()),
    });
    let places: FxHashMap<_, _> =
        inputs.iter().rev().enumerate().map(|(place, (_, bytes))| (bytes.as_ptr() as usize, (place, 0))).collect();
    let order = interleaved.then_some(&places);
    let remaining = bald_test_support_par::par(|par| {
        let mut extract = |objects: &mut Vec<_>, members, forced: &[usize]| {
            extract_archive_members_in(par, objects, (members, forced), false, false, &[], (None, order))
        };
        let mut line = Line::default();
        let (remaining, places) = extract(&mut objects, members.collect(), &[])?;
        line.note(1, places);
        load_overrides(par, &mut objects, remaining, (order, wait), &mut line, &mut extract)
    })
    .unwrap();
    let objects = objects.iter().map(|object| (object.name.clone(), object.layout_order)).collect();
    (objects, remaining.iter().map(|member| member.name().to_owned()).collect())
}

#[test]
fn indexed_rounds_load_what_whole_rounds_do() {
    let mut state = 1u64;
    let mut random = |below: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % below as u64) as usize
    };
    let mut long = 0;
    for case in 0..100 {
        let (links, noise) = (10 + random(40), random(30));
        let name = |link: usize| format!("_c{link}");
        let mut members = Vec::new();
        for link in 0..links {
            let mut symbols = vec![(name(link), Kind::Data), (name(link + 1), Kind::Common)];
            if random(100) < noise {
                symbols.push((name(links + 2 + random(9)), [Kind::Undefined, Kind::Common, Kind::Data][random(3)]));
            }
            members.push(symbols);
        }
        for _ in 0..random(noise + 1) {
            let kind = [Kind::Undefined, Kind::Common, Kind::Absolute, Kind::Code, Kind::Data];
            let first = random(links + 11);
            let second = first + 1 + random(5);
            members.push(vec![(name(first), kind[random(5)]), (name(second), kind[random(5)])]);
        }
        for at in (1..members.len()).rev() {
            members.swap(at, random(at + 1));
        }
        let archives = 1 + random(3);
        let mut inputs =
            vec![("main.o".to_owned(), object(&[(name(0), Kind::Common), (name(links + 3), Kind::Undefined)]))];
        for (index, symbols) in members.iter().enumerate() {
            let archive = index * archives / members.len();
            inputs.push((format!("lib{archive}.a(m{index}.o)"), object(symbols)));
        }
        for lazy in [false, true] {
            for interleaved in [false, true] {
                let whole = load(&inputs, lazy, interleaved, usize::MAX);
                for wait in [1, 2, ROUNDS] {
                    assert_eq!(load(&inputs, lazy, interleaved, wait), whole, "case {case}");
                }
                long += usize::from(whole.0.len() > 20);
            }
        }
    }
    assert!(long > 100, "only {long} long chains");
}

#[test]
fn a_long_chain_loads_every_member() {
    const LINKS: usize = 20_000;
    let mut inputs = vec![("main.o".to_owned(), object(&[("_c0".to_owned(), Kind::Common)]))];
    for link in 0..LINKS {
        let symbols = [(format!("_c{link}"), Kind::Data), (format!("_c{}", link + 1), Kind::Common)];
        inputs.push((format!("lib.a(m{link}.o)"), object(&symbols)));
    }
    let (objects, remaining) = load(&inputs, false, false, ROUNDS);
    assert!(remaining.is_empty());
    assert!(objects.iter().map(|(name, _)| name).eq(inputs.iter().map(|(name, _)| name)));
}

/// With a member loaded for a tentative name, all members have the order of the command line, whichever needs which.
#[test]
fn members_have_the_order_of_the_command_line() {
    let symbols = |defined: &str, kind, needs: &[(&str, Kind)]| {
        let needs = needs.iter().map(|&(name, kind)| (name.to_owned(), kind));
        object(&std::iter::once((defined.to_owned(), kind)).chain(needs).collect::<Vec<_>>())
    };
    let members = [
        ("data", symbols("_v", Kind::Data, &[("_need", Kind::Undefined), ("_w", Kind::Common)])),
        ("need", symbols("_need", Kind::Code, &[])),
        ("early", symbols("_early", Kind::Code, &[])),
        ("spare", symbols("_spare", Kind::Code, &[])),
        ("other", symbols("_w", Kind::Data, &[("_early", Kind::Undefined)])),
        ("used", symbols("_used", Kind::Code, &[])),
    ];
    let main = object(&[("_v".to_owned(), Kind::Common), ("_used".to_owned(), Kind::Undefined)]);
    for turn in 0..members.len() {
        for reversed in [false, true] {
            let mut order: Vec<_> = members.iter().collect();
            order.rotate_left(turn);
            if reversed {
                order.reverse();
            }
            let mut inputs = vec![("main.o".to_owned(), main.clone())];
            for (at, (name, bytes)) in order.iter().enumerate() {
                inputs.push((format!("lib{}.a({name}.o)", at / 3), bytes.clone()));
            }
            for wait in [1, 2, ROUNDS] {
                let (mut objects, remaining) = load(&inputs, false, false, wait);
                assert_eq!(remaining.len(), 1);
                objects.sort_by_key(|(_, place)| *place);
                let line = inputs.iter().map(|(name, _)| name).filter(|name| !remaining.contains(name));
                assert!(objects.iter().map(|(name, _)| name).eq(line), "{objects:?}");
            }
        }
    }
}
