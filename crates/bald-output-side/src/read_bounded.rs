pub fn read_bounded<const MAXIMUM: usize>(path: &Path) -> Option<Vec<u8>> {
    let file = bald_input_cache_io::open_regular::<false>(path).ok()?;
    if file.metadata().ok()?.len() > MAXIMUM as u64 {
        return None;
    }
    let mut bytes = Vec::new();
    file.take(MAXIMUM as u64 + 1).read_to_end(&mut bytes).ok()?;
    (bytes.len() <= MAXIMUM).then_some(bytes)
}
