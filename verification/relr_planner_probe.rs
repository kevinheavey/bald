// Compiled beside Spans so the comparison can see the compacted intervals.
fn main() {
    let cases = [
        (9, 2),
        (0, 0),
        (5, 8),
        (0, 4),
        (5, 1),
        (4, 1),
        (u64::MAX - 3, 10),
        (13, 1),
        (2, 2),
        (20, 2),
        (u64::MAX, 1),
        (0, 1),
    ];
    for mask in 0..1 << cases.len() {
        let ranges = cases.iter().enumerate().filter_map(|(i, &v)| (mask & (1 << i) != 0).then_some(v));
        let spans = Spans::new(ranges);
        for span in &spans.0 {
            print!("{}:{} ", span.first, span.last);
        }
        print!("|");
        for a in (0..=22).chain((u64::MAX - 4)..=u64::MAX) {
            print!("{}", u8::from(spans.contains(a)));
        }
        println!();
    }
}
