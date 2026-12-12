//! Decide the irreversible glibc arena policy before starting Wasm workers.

use crate::Options;
use anyhow::Result;
use bald_input_load::InputContext;

pub enum Inputs<'a> {
    Streaming,
    Staged(std::vec::IntoIter<Result<&'a [u8]>>),
}

impl<'a> Inputs<'a> {
    pub fn next(
        &mut self,
        par: &bald_par::Par,
        context: &InputContext<'a>,
        path: &std::path::Path,
    ) -> Result<&'a [u8]> {
        match self {
            Self::Streaming => bald_input_load::mmap_input(par, context, path),
            Self::Staged(inputs) => inputs.next().expect("I/O failures stop the loader"),
        }
    }

    /// LTO discovery sees the same bytes the loader will consume, including
    /// inputs without a seekable path. Leave the first error in the queue.
    pub fn remaining(
        &mut self,
        par: &bald_par::Par,
        context: &InputContext<'a>,
        paths: &[(std::path::PathBuf, bool)],
    ) -> impl Iterator<Item = &'a [u8]> {
        if matches!(self, Self::Streaming) {
            *self = Self::Staged(stage(par, context, paths).into_iter());
        }
        let Self::Staged(inputs) = self else { unreachable!() };
        inputs.as_slice().iter().map_while(|input| input.as_ref().ok().copied())
    }
}

fn stage<'a>(
    par: &bald_par::Par,
    context: &InputContext<'a>,
    paths: &[(std::path::PathBuf, bool)],
) -> Vec<Result<&'a [u8]>> {
    let mut inputs = Vec::with_capacity(paths.len());
    for (path, _) in paths {
        let input = bald_input_load::mmap_input(par, context, path);
        let failed = input.is_err();
        inputs.push(input);
        if failed {
            break;
        }
    }
    inputs
}

/// Keep each mapping for the ordinary loader rather than opening inputs twice.
/// Errors are consumed in command-line order, after flushing preceding native
/// inputs, just as in the streaming loader. Stop opening files on an I/O error.
pub fn preload<'a>(
    par: &bald_par::Par,
    context: &InputContext<'a>,
    opts: &Options,
    environment: bald_env::WorkerConfig,
) -> Inputs<'a> {
    if !cfg!(all(target_os = "linux", target_env = "gnu")) || !opts.lto_adapter.process_lifetime {
        return Inputs::Streaming;
    }
    // Explicitly serial LLVM cannot contend with another codegen worker.
    // Preserve its old heap policy and streaming input path without a census.
    if opts.lto_workers(environment.threads().unwrap_or(0)) == 1 {
        bald_alloc_pages::system_heap::limit_native_arenas();
        return Inputs::Streaming;
    }
    let inputs = stage(par, context, &opts.inputs);
    if inputs.iter().all(|input| input.as_ref().is_ok_and(|bytes| !may_use_llvm(bytes))) {
        bald_alloc_pages::system_heap::limit_native_arenas();
    }
    Inputs::Staged(inputs.into_iter())
}

/// Inline archive headers locate payloads without parsing symbols or copying
/// members. Thin archives and malformed headers are conservative: their later
/// inputs may need LLVM, so they retain independent system allocator arenas.
fn may_use_llvm(bytes: &[u8]) -> bool {
    if bald_llvm_lto::is_bitcode(bytes) || bytes.starts_with(bald_ar::THIN_MAGIC) {
        return true;
    }
    if !bytes.starts_with(bald_ar::ARCHIVE_MAGIC) {
        return false;
    }
    let mut offset = bald_ar::ARCHIVE_MAGIC.len();
    while offset < bytes.len() {
        let Ok(header) = bald_ar::Header::at(bytes, offset) else {
            return true;
        };
        let Some(size) = bald_ar::decimal_field(header.size_field()) else {
            return true;
        };
        let Some(mut body) = bald_ar::member_body(bytes, header.body_start(), size) else {
            return true;
        };
        if let Some(name) = header.name_field().strip_prefix(b"#1/") {
            let Some(length) = bald_ar::decimal_field(name) else {
                return true;
            };
            let Some(payload) = body.get(length..) else {
                return true;
            };
            body = payload;
        }
        if bald_llvm_lto::is_bitcode(body) {
            return true;
        }
        let Some(next) = bald_ar::next_member(header.body_start(), size) else {
            return true;
        };
        offset = next;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::may_use_llvm;

    #[test]
    fn discovery_leaves_the_same_bytes_and_first_error_for_the_loader() {
        bald_test_support_par::par(discovery);
    }

    fn discovery(par: &bald_par::Par) {
        let storage = bald_input_storage::LinkStorage::default();
        let context = bald_input_load::InputContext::new(
            &storage,
            bald_input_cache_state::CacheHandles::new(None).recorder(),
            false,
            false,
            None,
        );
        let path = std::path::PathBuf::from(".").join("Cargo.toml");
        let missing = path.join("missing");
        let paths = [(path.clone(), false), (missing.clone(), false), (path.clone(), false)];
        let mut inputs = super::Inputs::Streaming;
        let noted = inputs.remaining(par, &context, &paths).collect::<Vec<_>>();
        assert_eq!(noted.len(), 1);
        let staged = inputs.next(par, &context, &path).unwrap();
        assert!(std::ptr::eq(noted[0], staged));
        assert!(inputs.next(par, &context, &missing).is_err());
    }

    fn member(archive: &mut Vec<u8>, name: &str, body: &[u8]) {
        archive
            .extend_from_slice(format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 0, 0, body.len()).as_bytes());
        archive.extend_from_slice(body);
        if !body.len().is_multiple_of(2) {
            archive.push(b'\n');
        }
    }

    #[test]
    fn loose_native_and_both_bitcode_encodings() {
        assert!(!may_use_llvm(b"\0asm\x01\0\0\0"));
        assert!(may_use_llvm(b"BC\xc0\xde"));
        assert!(may_use_llvm(b"\xde\xc0\x17\x0b"));
    }

    #[test]
    fn native_archives_and_late_gnu_or_bsd_bitcode() {
        let mut archive = bald_ar::ARCHIVE_MAGIC.to_vec();
        member(&mut archive, "native.o/", b"\0asm\x01\0\0\0");
        member(&mut archive, "lib.rmeta/", b"rust metadata");
        assert!(!may_use_llvm(&archive));
        let mut gnu = archive.clone();
        member(&mut gnu, "later.o/", b"BC\xc0\xde");
        assert!(may_use_llvm(&gnu));
        member(&mut archive, "#1/4", b"nameBC\xc0\xde");
        assert!(may_use_llvm(&archive));
    }

    #[test]
    fn uncertain_inputs_keep_parallel_arenas() {
        assert!(may_use_llvm(bald_ar::THIN_MAGIC));
        assert!(may_use_llvm(b"!<arch>\nbad header"));
        let mut archive = bald_ar::ARCHIVE_MAGIC.to_vec();
        member(&mut archive, "#1/999", b"short");
        assert!(may_use_llvm(&archive));
    }
}
