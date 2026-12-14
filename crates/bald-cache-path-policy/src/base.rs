impl CachePaths {
    /// Refuse a cache path that already names a file other than a Bald
    /// cache: publishing the cache would replace it (`--cache notes.txt`, or
    /// `--cache main.o` where `main.o` is not an input of this link). An
    /// empty file holds nothing to lose.
    pub fn check_base(&self) -> Result<()> {
        use std::io::Read as _;
        let Ok(mut file) = std::fs::File::open(&self.base) else {
            return Ok(());
        };
        if !file.metadata().is_ok_and(|metadata| metadata.is_file() && metadata.len() != 0) {
            return Ok(());
        }
        let mut magic = [0; 8];
        if file.read_exact(&mut magic).is_ok() && is_cache_magic(&magic) {
            return Ok(());
        }
        Err(conflict::not_a_cache(&self.base))
    }
}

/// The leading bytes of a cache file at an explicit cache path.
fn is_cache_magic(magic: &[u8; 8]) -> bool {
    matches!(magic, b"BALDHCE\0" | b"BALDHCF\0")
}
