//! An output as a relink cache records and checks it, from one open: its
//! metadata, handle identity and change time. Windows metadata has no change
//! time, so it is read from the handle (`handle_change_time_ns`); like a Unix
//! ctime it moves on an in-place write even when the mtime is put back.
use bald_cache_output_identity::CacheOutputIdentity;
use bald_input_name::MetadataIdentity;
use std::path::Path;

pub struct OutputStat {
    pub metadata: std::fs::Metadata,
    pub identity: MetadataIdentity,
    pub change_ns: u64,
}

impl OutputStat {
    /// The identity a cache records for this output.
    pub fn cache_identity(&self) -> CacheOutputIdentity {
        CacheOutputIdentity::new(self.identity, self.change_ns)
    }
}

/// [`OutputStat`] of the open `file`.
pub fn stat_output_file(file: &std::fs::File) -> Option<OutputStat> {
    let metadata = file.metadata().ok()?;
    #[cfg(unix)]
    let identity = bald_input_name::metadata_identity(&metadata);
    #[cfg(windows)]
    let identity = bald_input_name::file_identity(file, &metadata)?;
    let change_ns = bald_input_name::handle_change_time_ns(file, &metadata);
    Some(OutputStat { metadata, identity, change_ns })
}

/// [`OutputStat`] of the file at `path`. Windows opens it; Unix reads the
/// change time from the same stat.
pub fn stat_output(path: &Path) -> Option<OutputStat> {
    #[cfg(unix)]
    {
        let metadata = std::fs::metadata(path).ok()?;
        let identity = bald_input_name::metadata_identity(&metadata);
        let change_ns = bald_input_name::change_time_ns(&metadata);
        Some(OutputStat { metadata, identity, change_ns })
    }
    #[cfg(windows)]
    {
        stat_output_file(&std::fs::File::open(path).ok()?)
    }
}
