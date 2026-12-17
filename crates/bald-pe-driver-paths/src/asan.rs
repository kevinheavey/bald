use super::{DefaultLibraryCache, LibraryMode, Request, find_pe_default_library};
use anyhow::Result;
use bald_input_cache_state::CacheRecorder;
use bald_pe_asan_libs::{Inference, Request as AsanRequest, SOURCE};
use rustc_hash::FxHashSet;
use std::path::PathBuf;

pub(super) fn infer(
    inference: &Inference,
    cache: &mut DefaultLibraryCache,
    visited: &mut FxHashSet<Vec<u8>>,
    (dirs, recorder): (&[PathBuf], CacheRecorder<'_>),
    (suppress_all, suppressed): (bool, &FxHashSet<Vec<u8>>),
) -> Result<Option<(PathBuf, String, LibraryMode)>> {
    if suppress_all || !inference.requested() {
        return Ok(None);
    }
    let is_suppressed =
        |path: &std::path::Path| suppressed.contains(&path.as_os_str().as_encoded_bytes().to_ascii_lowercase());
    for request in inference.requests(&cache.loaded_names, &cache.asan_archives).into_iter().flatten() {
        match request {
            AsanRequest::Promote(path) if !is_suppressed(&path) => {
                return Ok(Some((path, SOURCE.to_owned(), LibraryMode::Promote)));
            }
            AsanRequest::Promote(_) => {}
            AsanRequest::Search { name, sibling, whole } => {
                let mode = if whole { LibraryMode::Whole } else { LibraryMode::Lazy };
                if let Some(sibling) = sibling {
                    let encoded = bald_input_file_name::of_path(&sibling);
                    let (path, found) =
                        find_pe_default_library(encoded.as_bytes(), &[], recorder, cache.overlay.as_deref(), false)?;
                    if found {
                        if !cache.loaded.contains(&path) && !is_suppressed(&path) {
                            return Ok(Some((path, SOURCE.to_owned(), mode)));
                        }
                        continue;
                    }
                }
                let request = Request { name: name.as_bytes(), source: SOURCE, suppress_all, suppressed };
                if let Some((path, source)) = request.select(cache, visited, dirs, recorder)? {
                    return Ok(Some((path, source, mode)));
                }
            }
        }
    }
    Ok(None)
}
