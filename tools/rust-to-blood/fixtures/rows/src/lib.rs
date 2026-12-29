//! Structs with a list of `&mut [T]`. Nothing can fill such a list yet.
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
