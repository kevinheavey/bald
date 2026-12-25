use bald_macho_names::{NameId, NameTable};
use bald_macho_strtab::{Claims, append, write};
use bald_macho_symtab_events::{Event, Name, symbol};
use bald_macho_types::Nlist64;
use rustc_hash::FxHashMap;

/// Each row's string offset and value, the strings, and each chunk's first row.
type Table = (Vec<(u32, u64)>, Vec<u8>, Vec<usize>);

fn table(workers: usize, names: &NameTable<'_>, stages: Vec<Vec<Event<'static>>>) -> Table {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        let claims = Claims::new(names);
        // Claimed last first, as when a later chunk is ready before.
        let mut chunks: Vec<_> =
            stages.into_iter().enumerate().rev().map(|(number, events)| claims.chunk(number, events)).collect();
        chunks.reverse();
        let (rows, strings, starts) = write(par, names, claims, chunks, (1, 9)).unwrap();
        assert!(rows.capacity() > rows.len() && strings.capacity() >= strings.len() + 9);
        (rows.iter().map(|row| (row.n_strx, row.n_value)).collect(), strings, starts)
    })
}

fn row(name: Name<'static>, value: u64) -> Event<'static> {
    symbol(name, 0, 0, value)
}

#[test]
fn a_name_is_stored_once_where_its_first_event_stands() {
    let mut names = NameTable::default();
    let [a, b, empty, _unused] = [b"_a".as_slice(), b"_bb", b"", b"_unused"].map(|name| names.intern_unchecked(name));
    let named = Name::Named;
    for workers in [1, 4] {
        let definition = Nlist64 { n_strx: 0, n_type: 0, n_sect: 0, n_desc: 0, n_value: 0 };
        let stages = vec![
            vec![row(Name::Owned(b"/x.o".to_vec()), 1), row(Name::Bytes(b""), 2)],
            vec![],
            vec![
                Event::Intern(named(b)),
                row(named(empty), 3),
                row(named(b), 4),
                Event::Defined(b"_defined", definition),
                row(Name::Bytes(b"/x.o"), 5),
            ],
            vec![row(named(a), 6), row(named(a), 7), row(Name::Bytes(b"__mh"), 8), row(named(b), 9)],
        ];
        let (rows, strings, starts) = table(workers, &names, stages);
        assert_eq!(strings, b"\0/x.o\0_bb\0_a\0__mh\0");
        assert_eq!(rows, [(1, 1), (0, 2), (0, 3), (6, 4), (1, 5), (10, 6), (10, 7), (13, 8), (6, 9)]);
        assert_eq!(starts, [0, 2, 2, 5]);
    }
}

#[test]
fn many_chunks_match_a_serial_table() {
    let mut names = NameTable::default();
    let ids: Vec<NameId> = (0..400).map(|i| names.intern_unchecked(format!("_name{i}").as_bytes())).collect();
    let picks: Vec<Vec<usize>> =
        (0..97).map(|chunk| (0..chunk % 23).map(|at| (chunk * 7919 + at * 31) % 400).collect()).collect();
    let (mut offsets, mut strings, mut rows) = (FxHashMap::default(), vec![0], Vec::new());
    for &pick in picks.iter().flatten() {
        let name = format!("_name{pick}");
        rows.push((
            *offsets.entry(pick).or_insert_with(|| append(&mut strings, name.as_bytes()).unwrap()),
            pick as u64,
        ));
    }
    for workers in [1, 8] {
        let stages = picks.iter().map(|chunk| chunk.iter().map(|&pick| row(Name::Named(ids[pick]), pick as u64)));
        let (actual_rows, actual_strings, _) = table(workers, &names, stages.map(Iterator::collect).collect());
        assert_eq!(actual_strings, strings);
        assert_eq!(actual_rows, rows);
    }
}
