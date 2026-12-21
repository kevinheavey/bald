use std::path::Path;

/// Render only if a map was requested. If both destinations are used,
/// failure of the file write stops the link before anything is printed.
#[inline(always)]
pub fn dispatch<T: AsRef<[u8]>, E>(
    destinations: (Option<&Path>, bool),
    lld: bool,
    cross_reference: &[u8],
    render: impl FnOnce(bool) -> T,
    file: impl FnOnce(&Path, &[u8]) -> Result<(), E>,
    stdout: impl FnOnce(&[u8]) -> Result<(), E>,
) -> Result<(), E> {
    dispatch_parts(destinations, lld, cross_reference, render, file, stdout)
}

/// Use the same rendering and error order for a sequence of buffers.
#[inline(always)]
pub fn dispatch_parts<T: AsRef<[Part]>, E, Part>(
    (path, print): (Option<&Path>, bool),
    lld: bool,
    cross_reference: &[Part],
    render: impl FnOnce(bool) -> T,
    file: impl FnOnce(&Path, &[Part]) -> Result<(), E>,
    stdout: impl FnOnce(&[Part]) -> Result<(), E>,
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
