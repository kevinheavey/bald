//! Lists of `&mut [T]`. One in a struct can't be filled yet.
pub struct Layout<'link> {
    pub rows: Vec<&'link mut [u32]>,
    pub count: u32,
}

impl Layout<'_> {
    fn at(&self, i: usize, j: usize) -> u32 {
        self.rows[i][j]
    }
    fn set(&mut self, i: usize, j: usize, x: u32) {
        self.rows[i][j] = x;
    }
    fn total(&self) -> usize {
        self.rows.iter().map(|row| row.len()).sum()
    }
}

fn total(rows: &[&mut [u32]]) -> usize {
    rows.iter().map(|row| row.len()).sum()
}

#[test]
fn no_rows() {
    let mut layout = Layout { rows: Vec::new(), count: 3 };
    assert_eq!((layout.total(), total(&layout.rows), layout.count, layout.rows.len()), (0, 0, 3, 0));
    if layout.count == 0 {
        layout.set(0, 0, layout.at(1, 1));
    }
}

pub struct Table {
    starts: Vec<usize>,
    entries: Vec<u32>,
}

impl Table {
    fn new(lengths: &[usize]) -> Self {
        let mut starts = vec![0];
        for n in lengths {
            starts.push(starts[starts.len() - 1] + n);
        }
        let entries = (0..starts[starts.len() - 1] as u32).collect();
        Self { starts, entries }
    }
    fn iter_mut(&mut self) -> impl Iterator<Item = &mut [u32]> {
        self.starts.windows(2).map(|range| range[1] - range[0]).scan(self.entries.as_mut_slice(), |rest, length| {
            let (row, others) = std::mem::take(rest).split_at_mut(length);
            *rest = others;
            Some(row)
        })
    }
}

#[test]
fn rows_of_a_table() {
    let mut table = Table::new(&[2, 0, 3]);
    let rows: Vec<&mut [u32]> = table.iter_mut().collect();
    let mut widest = 0;
    for (i, row) in rows.into_iter().enumerate() {
        widest = widest.max(row.len());
        for x in row {
            *x = *x * 10 + i as u32;
        }
    }
    assert_eq!((widest, &table.entries[..]), (3, &[0, 10, 22, 32, 42][..]));
    let rows: Vec<_> = table.iter_mut().collect();
    for (row, by) in rows.into_iter().zip([1, 2]) {
        row.iter_mut().for_each(|x| *x += by);
    }
    assert_eq!(table.entries, [1, 11, 22, 32, 42]);
    let mut none = Table::new(&[]);
    let rows: Vec<_> = none.iter_mut().collect();
    assert_eq!(rows.into_iter().count(), 0);
}

pub fn rows_given(rows: Vec<&mut [u32]>, by: &[u32]) -> usize {
    let mut seen = 0;
    for (row, by) in rows.into_iter().zip(by) {
        row.iter_mut().for_each(|x| *x += by);
        seen += row.len();
    }
    seen
}

pub fn given_away(table: &mut Table) -> usize {
    let rows: Vec<_> = table.iter_mut().collect();
    rows_given(rows, &[1, 2])
}

pub fn rows_twice(table: &mut Table) -> usize {
    let rows: Vec<&mut [u32]> = table.iter_mut().collect();
    let count = rows.len();
    for row in rows {
        row.fill(0);
    }
    count
}

pub fn rows_sometimes(table: &mut Table, clear: bool) {
    let rows: Vec<&mut [u32]> = table.iter_mut().collect();
    if clear {
        for row in rows {
            row.fill(0);
        }
    }
}

/// `limit` changes before the rows are used.
pub fn rows_with_more(xs: &mut [u32]) {
    let mut limit = 2;
    let rows: Vec<&mut [u32]> = xs.chunks_mut(limit).collect();
    limit += 1;
    for row in rows {
        row.fill(limit as u32);
    }
}

// Refused: a list that owns its rows would not change what they refer to.
pub fn given(row: &mut [u32]) {
    let mut layout = Layout { rows: vec![row], count: 1 };
    layout.set(0, 0, 7);
}

pub fn pushed() -> u32 {
    let mut row = vec![1, 2];
    let mut layout = Layout { rows: Vec::new(), count: 1 };
    layout.rows.push(&mut row);
    layout.set(0, 0, 7);
    row[0]
}

pub fn collected(row: &mut [u32]) {
    let mut layout = Layout { rows: row.chunks_mut(2).collect(), count: 1 };
    layout.set(0, 0, 7);
}

pub fn replaced<'a>(layout: &mut Layout<'a>, row: &'a mut [u32]) {
    layout.rows[0] = row;
}

pub fn taken(layout: Layout<'_>) {
    for row in layout.rows {
        row[0] = 1;
    }
}
