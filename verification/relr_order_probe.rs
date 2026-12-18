fn show(n: usize, mask: u64, relative: u32) {
    let mut xs: Vec<Rela> = (0..n)
        .map(|i| {
            let sym = if i % 2 == 0 { 0 } else { u32::MAX };
            let offset = u64::MAX - i as u64;
            let kind = if mask.rotate_right(i as u32) & 1 == 1 { relative } else { relative ^ (1 << 31) };
            let addend = [i64::MIN, -1, i64::MAX, 0][i % 4];
            Rela { offset, sym, kind, addend }
        })
        .collect();
    let input = xs
        .iter()
        .map(|r| format!("{},{},{},{}", r.offset, r.sym, r.kind, r.addend as u64))
        .collect::<Vec<_>>()
        .join(",");
    let ordered = Ordered::new(&mut xs, relative);
    let words = ordered
        .records
        .iter()
        .flat_map(|r| {
            let bytes = r.encode();
            [0, 8, 16].map(|i| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap()).to_string())
        })
        .collect::<Vec<_>>()
        .join(",");
    println!("{relative}|{input}|{}|{words}", ordered.prefix().len());
}
fn main() {
    for n in 0..=8 {
        for mask in 0..(1 << n) {
            show(n, mask, 8);
        }
    }
    for n in [19, 20, 21, 31, 32, 33, 64, 257] {
        show(n, 0, 0);
        show(n, u64::MAX, u32::MAX);
        show(n, 0x74d78329e46153c2, 1027);
    }
}
