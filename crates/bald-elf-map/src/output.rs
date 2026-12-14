use std::path::Path;

/// Render only if a map was requested. If both destinations are used,
/// failure of the file write stops the link before anything is printed.
#[inline(always)]
pub fn dispatch<T: AsRef<[u8]>, E>(
    (path, print): (Option<&Path>, bool),
    lld: bool,
    cross_reference: &[u8],
    render: impl FnOnce(bool) -> T,
    file: impl FnOnce(&Path, &[u8]) -> Result<(), E>,
    stdout: impl FnOnce(&[u8]) -> Result<(), E>,
) -> Result<(), E> {
    if path.is_none() && !print {
        if !cross_reference.is_empty() {
            stdout(cross_reference)?;
        }
        return Ok(());
    }
    let map = render(lld);
    if let Some(path) = path {
        file(path, map.as_ref())?;
    }
    if print {
        stdout(map.as_ref())?;
    }
    Ok(())
}

#[cfg(kani)]
mod proofs;
