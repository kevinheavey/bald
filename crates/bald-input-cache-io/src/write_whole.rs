/// Write all of `bytes`, from `offset` on. `write` writes a prefix of what it
/// is given at an offset and returns its length, or None if a signal came
/// first. The result is false if a call wrote nothing.
pub(super) fn write_with<E>(
    mut bytes: &[u8],
    mut offset: u64,
    mut write: impl FnMut(&[u8], u64) -> Result<Option<usize>, E>,
) -> Result<bool, E> {
    while !bytes.is_empty() {
        match write(bytes, offset)? {
            Some(0) => return Ok(false),
            Some(n) => {
                bytes = &bytes[n..];
                offset += n as u64;
            }
            None => {}
        }
    }
    Ok(true)
}
