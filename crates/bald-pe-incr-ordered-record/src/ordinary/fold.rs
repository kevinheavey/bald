{
    let mut i = 0;
    while i < all.len() {
        let (j, oi, (out, start, len)) = next_run(all, i);
        runs[oi as usize].push((out, start, len));
        i = j;
    }
    runs
}
