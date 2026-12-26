//! An independent snapshot taken while rustc is still waiting for an ELF
//! output without a content seal. A read lease lets teardown do the copy.
use bald_atomic_write::Temporary;
use std::fs::Metadata;
use std::io;
use std::path::Path;

pub struct Snapshot {
    copy: Temporary,
    metadata: Metadata,
    #[cfg(target_os = "linux")]
    output: std::path::PathBuf,
    #[cfg(target_os = "linux")]
    guarded: Option<(std::fs::File, bald_output_lease::ReadLease)>,
}

impl Snapshot {
    pub fn method(&self) -> &'static str {
        #[cfg(target_os = "linux")]
        if self.guarded.is_some() {
            return "read lease";
        }
        "reflink"
    }

    #[cfg(target_os = "linux")]
    pub(super) fn capture(
        output: &Path,
        cache: &Path,
        expected: bald_cache_output_identity::CacheOutputIdentity,
    ) -> io::Result<Self> {
        use std::fs::File;

        let source = File::open(output)?;
        let metadata = source.metadata()?;
        if bald_cache_output_identity::CacheOutputIdentity::of(&metadata, bald_input_name::metadata_identity(&metadata))
            != expected
        {
            return Err(io::Error::other("published output changed before capture"));
        }
        let directory = cache.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let copy = Temporary::new_in(directory, 0o600)?;
        let lease = bald_output_lease::ReadLease::acquire(&source).ok();
        if lease.is_none() {
            bald_output_retain_sparse::reflink(&source, copy.file.as_file())?;
        }
        if super::metadata_stamp(&metadata) != super::metadata_stamp(&source.metadata()?) {
            return Err(io::Error::other("output changed during capture"));
        }
        Ok(Self { copy, metadata, output: output.to_owned(), guarded: lease.map(|lease| (source, lease)) })
    }

    /// Publish only once the link has committed. The cache stamp must be
    /// taken after the rename, which changes ctime, from this copy's fd.
    pub(super) fn retain(self, cache: &Path, unwritten: &[(u64, u64)]) -> io::Result<()> {
        let kept = super::path_beside(cache);
        #[cfg(target_os = "linux")]
        let spare = bald_output_spare::beside(&kept);
        #[cfg(target_os = "linux")]
        if let Some((source, lease)) = self.guarded {
            let (len, interrupted) =
                (self.metadata.len(), || io::Error::other("a writer interrupted output retention"));
            // Clone if possible, else write over the previous output as `linux::copy` does.
            let cloned = bald_output_retain_sparse::reflink(&source, self.copy.file.as_file()).is_ok();
            if !cloned && let Some(file) = bald_output_retain_sparse::claim_spare(&spare, &source, len) {
                // Dropping an unfinished lease releases a waiting writer too.
                let filled = bald_output_retain_sparse::fill_spare(&source, &file, len, unwritten);
                if let Err(error) = filled.and_then(|()| lease.finish().then_some(()).ok_or_else(interrupted)) {
                    let _ = std::fs::remove_file(&spare);
                    return Err(error);
                }
                file.set_permissions(self.metadata.permissions())?;
                file.set_modified(self.metadata.modified()?)?;
                std::fs::rename(&spare, &kept)?;
                bald_output_spare::name(&self.output, &spare);
                let stamp = super::metadata_stamp(&file.metadata()?);
                return bald_atomic_write::replace(&super::stamp_path(&kept), &stamp);
            }
            if !cloned {
                bald_output_spare::drop_name(&spare, &self.output);
                bald_output_retain_sparse::copy_guarded(&source, self.copy.file.as_file(), len, unwritten)?;
            }
            if !lease.finish() {
                return Err(interrupted());
            }
        }
        #[cfg(not(target_os = "linux"))]
        let _ = unwritten;
        self.copy.file.as_file().set_permissions(self.metadata.permissions())?;
        self.copy.file.as_file().set_modified(self.metadata.modified()?)?;
        let file = self.copy.file.persist(&kept)?;
        #[cfg(target_os = "linux")]
        if self.metadata.len() >= bald_output_spare::LEAST {
            bald_output_spare::name(&self.output, &spare);
        }
        bald_atomic_write::replace(&super::stamp_path(&kept), &super::metadata_stamp(&file.metadata()?))
    }
}
