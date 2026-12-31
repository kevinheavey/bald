//! End-to-end corpus scan without diagnostics or per-name output.
use std::hint::black_box;
fn main() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut names = Vec::new();
    for row in text.lines() {
        names.push(row.split_once('\t').unwrap().0.as_bytes());
    }
    assert_eq!(names.len(), 27510);
    let mut total = 0usize;
    for _ in 0..4 {
        for name in &names {
            let g = bald_demangle::gnu(black_box(*name));
            let l = bald_demangle::llvm(black_box(*name));
            total += black_box(&g).as_ref().map_or(0, |s| s.len() + 1);
            total += black_box(&l).as_ref().map_or(0, |s| s.len() + 1);
        }
    }
    println!("{total}");
}
