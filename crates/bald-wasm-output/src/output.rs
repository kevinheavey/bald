//! Stage large literal data in the destination filesystem before atomic publication.
use anyhow::Result;
use bald_error::implementation::io_context_message as io_msg;
use std::io::Write;
use std::path::Path;

pub struct Staged(tempfile::NamedTempFile);

/// Only a final module whose consumers do not need the full buffer can
/// stream: not one that keeps room for a re-placing patch, which is laid
/// out around the whole image (`bald_wasm_room::reserve`).
pub struct StageTarget<'a>(&'a Path);

impl<'a> StageTarget<'a> {
    /// `data` is the size of the module's literal data.
    pub fn for_options(opts: &'a bald_wasm_options::Options, data: usize) -> Option<Self> {
        let whole = opts.relocatable() || opts.emit_relocs || opts.print_map || opts.map.is_some();
        let room = opts.reserves_room() && data < bald_wasm_room::LARGE;
        (!whole && opts.build_id.is_none() && !room).then_some(Self(&opts.module.output))
    }

    pub fn stage<'b>(
        self,
        prefix: &[u8],
        segments: impl Iterator<Item = (Option<u64>, &'b [u8])> + Clone,
        memory64: bool,
    ) -> Result<Staged> {
        let mut file = temporary_for(self.0)?;
        let mut sparse = bald_output_bytes::SparseFileWriter::new(file.as_file_mut())?;
        let mut writer = std::io::BufWriter::with_capacity(64 * 1024, &mut sparse);
        writer.write_all(prefix)?;
        crate::segments::write_data(&mut writer, segments, memory64)?;
        writer.flush()?;
        drop(writer);
        Ok(Staged(file))
    }
}
impl Staged {
    pub fn finish(mut self, tail: &[u8], path: &Path) -> Result<()> {
        self.0.write_all(tail)?;
        if bald_special_output::is_special(path) {
            self.0.flush()?;
            return bald_special_output::copy_into(self.0.path(), path);
        }
        publish(self.0, path)
    }

    pub fn complete(mut self, tail: &[u8]) -> Result<tempfile::NamedTempFile> {
        self.0.write_all(tail)?;
        self.0.flush()?;
        Ok(self.0)
    }
}

/// A temporary file for linking `output`: beside it, to rename it into
/// place, or for a device such as `/dev/null`, whose directory need not be
/// writable, in the system's temporary directory.
pub fn temporary_for(output: &Path) -> Result<tempfile::NamedTempFile> {
    let special = bald_special_output::is_special(output).then(std::env::temp_dir);
    let beside = || output.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    temporary(special.as_deref().unwrap_or_else(beside)).map_err(|error| {
        // tempfile appends the random name it tried, which means nothing to
        // the user and changes between links.
        let text = error.to_string();
        let text = text.rsplit_once(" at path ").map_or(text.as_str(), |(cause, _)| cause);
        io_msg(
            std::io::Error::new(error.kind(), text.to_owned()),
            format!("cannot create output file {}", output.display()),
        )
    })
}

/// A temporary output in `parent`, created like the ELF outputs and
/// wasm-ld's: mode 0777 less the umask, rather than tempfile's 0600.
fn temporary(parent: &Path) -> std::io::Result<tempfile::NamedTempFile> {
    let mut builder = tempfile::Builder::new();
    #[cfg(unix)]
    let builder = {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(std::fs::Permissions::from_mode(0o777))
    };
    #[cfg(not(unix))]
    let builder = &mut builder;
    builder.tempfile_in(parent)
}

/// Rename a finished temporary output to `path` without renaming over the
/// previous one, which on ext4 would write the whole new file to disk inside
/// the rename (see `bald_output_stage`); the previous output is then removed.
pub fn publish(temporary: tempfile::NamedTempFile, path: &Path) -> Result<()> {
    let temporary = temporary.into_temp_path();
    let previous = bald_output_stage::publish(&temporary, path)
        .map_err(|error| io_msg(error, format!("writing {}", path.display())))?;
    // Published: the temporary name now holds the previous output, if any.
    let _ = temporary.keep();
    if let Some(previous) = previous {
        let _ = std::fs::remove_file(previous);
    }
    Ok(())
}

pub enum Image {
    Full(Vec<u8>),
    Staged { prefix: Staged, remaining: Vec<u8> },
}
pub struct Linked {
    pub image: Image,
    /// Where each object's chunks went, when a later link may patch them.
    pub placed: Option<Vec<bald_wasm_incr_snapshot::record::Placed>>,
    /// What keeps each function import live (`bald_wasm_import_witness`)
    /// and where the merged strings are, for a re-placing patch.
    pub facts: bald_wasm_replace_state::Facts,
    /// Where the data ends in memory, for a re-placing patch.
    pub data_end: u64,
    /// Where room after the data must stop (`Options::room_limit`).
    pub room_limit: u64,
    /// The link's pool, to write a large module with.
    pub workers: Option<bald_wasm_inputs::inputs::ArchivePool>,
}

impl Linked {
    pub fn new(bytes: Vec<u8>) -> Self {
        Self {
            image: Image::Full(bytes),
            placed: None,
            facts: Default::default(),
            data_end: 0,
            room_limit: 0,
            workers: None,
        }
    }
}

#[test]
fn only_final_modules_can_stream() {
    use bald_wasm_output_kind::OutputKind;
    let mut opts = bald_wasm_options::Options::default();
    for kind in [OutputKind::Executable, OutputKind::Pie, OutputKind::Shared] {
        opts.module.kind = kind;
        assert!(StageTarget::for_options(&opts, 0).is_some());
    }
    for kind in [OutputKind::Relocatable, OutputKind::RelocatableShared] {
        opts.module.kind = kind;
        assert!(StageTarget::for_options(&opts, 0).is_none());
    }
}

/// Room for patches takes two more copies of the module in memory: a link
/// with 2 GiB of data ran out of memory making it.
#[test]
fn large_incremental_modules_stream_without_room() {
    let opts = bald_wasm_options::Options { incremental: true, ..Default::default() };
    assert!(opts.reserves_room());
    assert!(StageTarget::for_options(&opts, bald_wasm_room::LARGE - 1).is_none());
    assert!(StageTarget::for_options(&opts, bald_wasm_room::LARGE).is_some());
}
