/// Stream validated record views without allocating a second pointer table.
pub fn record_iter(mut bytes: &[u8]) -> impl Iterator<Item = Result<&[u8]>> {
    std::iter::from_fn(move || {
        if bytes.is_empty() {
            return None;
        }
        let record = (|| {
            let size = usize::from(u16_at(bytes, 0)?) + 2;
            ensure!(size >= 4, "CodeView record is shorter than its header");
            let record = bytes.get(..size).context("truncated CodeView record")?;
            bytes = &bytes[size..];
            Ok(record)
        })();
        if record.is_err() {
            bytes = &[];
        }
        Some(record)
    })
}
