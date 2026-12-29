//! Direct MSVC backend. Windows CLI links call C2 directly. On a
//! Unix host the companion Windows binary runs the same code under Wine.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
use anyhow::Result;
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
use std::path::Path;

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
mod windows;

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
use bald_c2_inputs::resolver::{Generated, Resolver};

/// For a single-link process only. C2 can retain handles and private
/// allocations after releasing all of its interfaces.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn native(
    dir: &Path,
    manifest: &[u8],
    resolver: &mut dyn Resolver,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Generated> {
    // Only another link can enter C2. Each link has its own pool and the
    // resolver's input reads and directive scans cannot start another
    // link. A turn can span those operations, unlike a blocking section.
    static SESSION: bald_par::Turnstile = bald_par::Turnstile::new();
    let _turn = SESSION.enter();
    windows::generate(dir, manifest, resolver, phase, None).map_err(|e| {
        if e.is::<bald_c2_toolset::UnknownPatch>() { e } else { anyhow::anyhow!("MSVC LTCG failed: {e:#}") }
    })
}

pub const INDEX_WORKER: &str = "--bald-c2-index-worker";

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn index_worker() -> Result<()> {
    let dir = std::env::current_dir()?;
    windows::index(&dir, &std::fs::read(dir.join("requests.c2"))?)
}

/// Run one staged compiler request. The driver owns library lookup and the
/// final PE link. Both the Wine companion and embedded Windows hosts
/// exchange the same object and selection files.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn codegen_worker() -> Result<()> {
    use std::fs;
    let dir = std::env::current_dir()?;
    let trace = dir.join("trace.c2");
    let mut resolver = bald_c2_inputs::resolver::Companion(&dir, trace.is_file().then(Vec::new));
    let result = native(&dir, &fs::read(dir.join("inputs.c2"))?, &mut resolver, &mut |_| {})?;
    if let Some(data) = resolver.1 {
        let temp = dir.join("trace.tmp");
        if fs::write(&temp, data).is_ok() {
            let _ = fs::rename(temp, trace);
        }
    }
    result.write(&dir)
}
