//! Cross-crate slice access, in-place updates and both position-ordering paths.
use bald_ragged_table::{RaggedSet, RaggedTable};

#[inline(never)]
pub fn read(table: &RaggedTable<u32>, row: usize, column: usize) -> u32 {
    table[row][column]
}

#[inline(never)]
pub fn overwrite(table: &mut RaggedTable<u32>, row: usize, column: usize, value: u32) {
    table[row][column] = value;
}

fn main() {
    let lengths = (0..512usize).map(|row| row % 16);
    let mut table = RaggedTable::from_fn(lengths, |r, c| (r * 16 + c) as u32);
    assert!(table[16].is_empty());
    assert_eq!(&table[2], &[32, 33]);
    let mut visited = RaggedSet::new((0..512usize).map(|row| row % 16));
    let mut count = 0;
    for r in (0..512usize).rev() {
        for c in (0..r % 16).rev() {
            assert!(visited.insert((r, c)));
            assert!(!visited.insert((r, c)));
            assert!(visited.contains(&(r, c)));
            let n = read(&table, r, c);
            assert_eq!(n, (r * 16 + c) as u32);
            overwrite(&mut table, r, c, n + 1);
            count += 1;
        }
    }
    let positions = visited.into_sorted_positions();
    assert_eq!(positions.len(), 3840);
    assert_eq!(positions.len(), count);
    let mut i = 0;
    for r in 0..512usize {
        let row = &mut table[r];
        for (c, element) in row.iter_mut().enumerate() {
            assert_eq!(positions[i], (r, c));
            assert_eq!(*element, (r * 16 + c + 1) as u32);
            *element += 1;
            i += 1;
        }
    }
    let mut sparse = RaggedSet::new([10000, 0, 33]);
    assert!(sparse.insert((2, 32)));
    assert!(sparse.insert((0, 31)));
    assert_eq!(sparse.into_sorted_positions(), vec![(0, 31), (2, 32)]);
    let mapped = table.map(|x| u64::from(x));
    let mut total = 0u64;
    for row in 0..mapped.row_count() {
        for &v in &mapped[row] {
            total += v;
        }
    }
    println!("positions={} sum={}", i, total);
}
