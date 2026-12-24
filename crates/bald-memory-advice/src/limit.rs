use nix::sys::resource::{RLIM_INFINITY, Resource, getrlimit};
use std::io::Read;

/// The address space that a finite `RLIMIT_AS` still leaves to this process,
/// or `None` without a limit. A reservation counts against it even with
/// `MAP_NORESERVE`, and so does the program itself, which a debug build makes
/// large. Allocators call this while they start, so it allocates nothing.
pub fn address_space_left() -> Option<u64> {
    let (limit, _) = getrlimit(Resource::RLIMIT_AS).ok()?;
    (limit != RLIM_INFINITY).then(|| limit.saturating_sub(mapped().unwrap_or(0)))
}

/// The first number in `statm` is the size of all mappings, in pages.
fn mapped() -> Option<u64> {
    let mut text = [0; 24];
    let read = std::fs::File::open("/proc/self/statm").ok()?.read(&mut text).ok()?;
    let pages = text[..read].split(|&byte| byte == b' ').next()?;
    let pages = std::str::from_utf8(pages).ok()?.parse::<u64>().ok()?;
    pages.checked_mul(super::pages::page_size() as u64)
}
