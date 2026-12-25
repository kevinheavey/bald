//! Streams placed as they are built end up in the file as if they had not been.
use bald_pdb_model::{OutputBytes, OutputPiece, OutputStream};
use bald_pdb_msf_file::place::Placer;
use bald_pdb_msf_file::prefix::{Batch, Head, Placed};
use bald_pdb_msf_file::write::write_msf_placed;
use rayon::prelude::*;

const BLOCK: usize = 4096;
/// A module's stream ends with this many bytes that change once all are built.
const CHANGING: usize = 4;

fn modules() -> Vec<Vec<u8>> {
    [0, 4, 700, BLOCK + 4, 3 * BLOCK + 9, 0, 5 << 20, 17 << 20, 40, 2 * BLOCK]
        .iter()
        .enumerate()
        .map(|(module, &size)| (0..size).map(|at| (at * 31 + at / 4096 + module * 7) as u8).collect())
        .collect()
}

/// Each module's words that are found out later: its offsets in the stream.
fn words(module: usize, size: usize) -> Vec<(usize, u32)> {
    [0, 8, 4096, 4092, 1 << 20]
        .into_iter()
        .filter(|at| at + 4 + CHANGING <= size)
        .map(|at| (at, (module * 1000 + at) as u32 ^ 0xdead_beef))
        .collect()
}

/// A file that takes streams from the start.
struct Early(bald_par::Mutex<Vec<u8>>);
impl OutputStream for Early {
    fn write(&self, piece: OutputPiece, _made: bool) {
        self.0.with(|file| {
            for (range, at) in &piece.parts {
                file[*at as usize..][..range.len()].copy_from_slice(&piece.bytes.get()[range.clone()]);
            }
        });
    }
}

/// The file and its GUID, written through a placer, over a file that is
/// there from the start or not.
fn write(par: &bald_par::Par, early: bool, block: Option<usize>) -> (Vec<u8>, [u8; 16]) {
    let modules = modules();
    let file = Early(bald_par::Mutex::new(vec![0; if early { 64 << 20 } else { 0 }]));
    let placer = Placer::new(modules.len(), BLOCK, true, early.then_some(&file as &dyn OutputStream));
    // Out of order, by several workers.
    par.into_iter(0..modules.len())
        .rev()
        .with_max_len(1)
        .for_each(|at| placer.submit(at, modules[at].clone(), CHANGING.min(modules[at].len())));
    let (mut batch, mut left) = placer.finish().unwrap();
    let mut file = file.0.into_inner();
    assert_eq!(batch.is_copied(), early);
    let (mut all, mut in_file) = (Vec::new(), Vec::new());
    for (at, module) in modules.iter().enumerate() {
        let head = if early { batch.head(at) } else { 0 };
        let words = words(at, module.len());
        for &(offset, word) in words.iter().filter(|(offset, _)| *offset >= head) {
            left[at][offset - head..][..4].copy_from_slice(&word.to_le_bytes());
        }
        all.push(words.iter().map(|&(_, word)| word).collect());
        in_file.push(words.into_iter().filter(|&(offset, _)| offset < head).collect());
    }
    batch.fill(par, &all, in_file);
    // The file's streams: two before the modules, one of them the GUID's.
    let mut streams = vec![vec![1; 10], vec![0; 40]];
    let mut heads = Vec::new();
    for at in 0..modules.len() {
        heads.push(Head { stream: streams.len(), batch: 0, row: at });
        streams.push(left[at][if early { 0 } else { batch.head(at) }..].to_vec());
    }
    let rows = if early { Vec::new() } else { left.iter().map(Vec::as_slice).collect() };
    let placed = Placed { batches: vec![(batch, rows)], heads };
    let guid = write_msf_placed(par, &streams, Some(&placed), block, true, &mut |size, populate| {
        file.resize(size, 0);
        populate(&mut file)
    });
    (file, guid.unwrap().unwrap())
}

fn expected() -> Vec<Vec<u8>> {
    let mut modules = modules();
    for (at, module) in modules.iter_mut().enumerate() {
        for (offset, word) in words(at, module.len()) {
            module[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
        }
    }
    modules
}

fn streams(file: &[u8], block: usize) -> Vec<Vec<u8>> {
    let word = |bytes: &[u8], at: usize| u32::from_le_bytes(bytes[at * 4..][..4].try_into().unwrap()) as usize;
    let gather = |blocks: &mut dyn Iterator<Item = usize>, size: usize| {
        let mut bytes: Vec<u8> = blocks.flat_map(|at| file[at * block..][..block].iter().copied()).collect();
        bytes.truncate(size);
        bytes
    };
    let (size, map) = (word(file, 11), word(file, 13));
    let directory = gather(&mut (0..size.div_ceil(block)).map(|at| word(&file[map * block..], at)), size);
    let count = word(&directory, 0);
    let mut next = 1 + count;
    (0..count)
        .map(|stream| {
            let size = word(&directory, 1 + stream);
            let first = next;
            next += size.div_ceil(block);
            gather(&mut (first..next).map(|at| word(&directory, at)), size)
        })
        .collect()
}

#[test]
fn a_file_does_not_depend_on_what_was_copied_early() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        let (late, late_guid) = write(par, false, None);
        let (early, early_guid) = write(par, true, None);
        assert_eq!(early_guid, late_guid);
        assert!(early == late, "the files differ");
        assert!(streams(&early, BLOCK)[2..] == expected());
        assert_eq!(streams(&early, BLOCK)[1][12..28], early_guid);
    });
}

#[test]
fn a_file_of_other_blocks_gets_what_was_copied_early() {
    bald_test_support_par::par(|par| {
        for early in [false, true] {
            let (file, guid) = write(par, early, Some(2 * BLOCK));
            assert!(streams(&file, 2 * BLOCK)[2..] == expected(), "early: {early}");
            assert_eq!(streams(&file, 2 * BLOCK)[1][12..28], guid);
        }
    });
}

#[test]
fn a_row_may_be_given_in_pieces() {
    let row: Vec<u8> = (0..(9 * BLOCK * BLOCK) as u32).map(|at| (at / 5) as u8).collect();
    let batch = Batch::leading(&[row.len() - 7], BLOCK, false).unwrap();
    let whole = Early(bald_par::Mutex::new(vec![0; 10 * BLOCK * BLOCK]));
    let shared: bald_pdb_model::SharedBytes = std::sync::Arc::new(row.clone());
    batch.stream(0, &shared, &whole);
    let pieces = Early(bald_par::Mutex::new(vec![0; 10 * BLOCK * BLOCK]));
    let mut at = 0;
    for size in (1..).map(|n| n * 700_001) {
        let end = (at + size).min(row.len());
        // Of what has another byte before it.
        let bytes = [&[0], &row[at..end]].concat();
        batch.stream_part(0, at, (OutputBytes::Owned(bytes), 1..1 + end - at), &pieces);
        at = end;
        if at == row.len() {
            break;
        }
    }
    let (whole, pieces) = (whole.0.into_inner(), pieces.0.into_inner());
    assert!(whole == pieces);
    assert!(whole[4 * BLOCK..].starts_with(&row[..BLOCK]));
    assert_eq!(batch.head(0), row.len() - BLOCK);
}
