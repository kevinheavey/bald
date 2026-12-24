//! Decide the irreversible glibc arena policy before starting Wasm workers.

use crate::Options;
use anyhow::Result;
use bald_error_core::ErrorKind;
use bald_input_load::InputContext;

type PathEntry = (std::path::PathBuf, bool);

pub struct Inputs<'p, 'a> {
    paths: std::slice::Iter<'p, PathEntry>,
    staged: Option<std::vec::IntoIter<Result<&'a [u8]>>>,
    position: usize,
}

pub struct Input<'p, 'a> {
    pub index: usize,
    pub entry: &'p PathEntry,
    pub bytes: Result<&'a [u8]>,
}

impl<'p, 'a> Inputs<'p, 'a> {
    fn streaming(paths: &'p [PathEntry]) -> Self {
        Self { paths: paths.iter(), staged: None, position: 0 }
    }

    pub fn next(&mut self, par: &bald_par::Par, context: &InputContext<'a>) -> Option<Input<'p, 'a>> {
        let entry = self.paths.next()?;
        let bytes = match &mut self.staged {
            None => bald_input_load::mmap_input(par, context, &entry.0),
            Some(inputs) => inputs.next()?,
        };
        let index = self.position;
        self.position += 1;
        Some(Input { index, entry, bytes })
    }

    /// Discover LTO inputs without consuming either paths or staged results,
    /// with the member files of thin archives, whose bitcode libLTO reads too.
    pub fn remaining(&mut self, par: &bald_par::Par, context: &InputContext<'a>) -> Vec<&'a [u8]> {
        let inputs = self.staged.get_or_insert_with(|| stage(par, context, self.paths.as_slice()).into_iter());
        let inputs = inputs.as_slice().iter().zip(self.paths.as_slice());
        let mut found = Vec::new();
        for (bytes, (path, _)) in inputs.map_while(|(input, path)| input.as_ref().ok().map(|&bytes| (bytes, path))) {
            found.push(bytes);
            found.extend(thin_members(par, context, path, bytes));
        }
        found
    }
}

/// The contents of a thin archive's members, which a malformed archive
/// leaves out: the loader reports it.
fn thin_members<'a>(
    par: &bald_par::Par,
    context: &InputContext<'a>,
    path: &std::path::Path,
    bytes: &'a [u8],
) -> Vec<&'a [u8]> {
    if !bytes.starts_with(bald_ar::THIN_MAGIC) {
        return Vec::new();
    }
    let members =
        bald_input_archive::parse_archive_with_unique_names_at_path::<false>(par, context, "", path, bytes, true);
    members.map(|members| members.into_iter().map(|member| member.data).collect()).unwrap_or_default()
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
pub fn preload<'p, 'a>(
    par: &bald_par::Par,
    context: &InputContext<'a>,
    opts: &'p Options,
    environment: bald_env::WorkerConfig,
) -> Inputs<'p, 'a> {
    if !cfg!(all(target_os = "linux", target_env = "gnu")) || !opts.lto_adapter.process_lifetime {
        return Inputs::streaming(&opts.inputs);
    }
    // Explicitly serial LLVM cannot contend with another codegen worker.
    // Preserve its old heap policy and streaming input path without a census.
    if opts.lto_workers(environment.threads().unwrap_or(0)) == 1 {
        bald_alloc_pages::system_heap::limit_native_arenas();
        return Inputs::streaming(&opts.inputs);
    }
    let inputs = stage(par, context, &opts.inputs);
    if inputs.iter().all(|input| input.as_ref().is_ok_and(|bytes| !may_use_llvm(bytes))) {
        bald_alloc_pages::system_heap::limit_native_arenas();
    }
    Inputs { staged: Some(inputs.into_iter()), ..Inputs::streaming(&opts.inputs) }
}

/// The link cannot open an input. Like wasm-ld, name every other input after
/// it that cannot be opened either, before stopping.
#[cold]
pub fn unopened(error: anyhow::Error, later: &[PathEntry], limit: usize) -> anyhow::Error {
    let later = later
        .iter()
        .filter_map(|(path, _)| Some(format!("cannot open {}: {}", path.display(), path.metadata().err()?)));
    let messages: Vec<_> =
        bald_wasm_output_kind::limit_errors(std::iter::once(format!("{error:#}")).chain(later), limit).collect();
    if messages.len() == 1 {
        error
    } else {
        bald_error::message(bald_error::category_in(&error).unwrap_or(ErrorKind::Environment), messages.join("\n"))
            .into()
    }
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
        let mut inputs = super::Inputs::streaming(&paths);
        let noted = inputs.remaining(par, &context);
        assert_eq!(noted.len(), 1);
        let first = inputs.next(par, &context).unwrap();
        assert_eq!(first.index, 0);
        assert_eq!(first.entry, &paths[0]);
        let staged = first.bytes.unwrap();
        assert!(std::ptr::eq(noted[0], staged));
        assert_eq!(inputs.remaining(par, &context).len(), 0);
        let failed = inputs.next(par, &context).unwrap();
        assert_eq!(failed.index, 1);
        assert_eq!(failed.entry, &paths[1]);
        assert!(failed.bytes.is_err());
        assert!(inputs.next(par, &context).is_none());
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
