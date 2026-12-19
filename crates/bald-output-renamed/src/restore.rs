/// One link's cleanup owns this slot. Workers can arm it but only the
/// owner can consume it, after the link has joined its workers.
#[derive(Default)]
pub struct Rollback(Mutex<Option<Box<MovedOutput>>>);

struct MovedOutput {
    output: PathBuf,
    previous: PathBuf,
    identity: MetadataIdentity,
    changed: Option<u64>,
    digest: bald_cache_output_identity::OutputDigest,
}

/// Only a verified output may be published under its old name.
struct Unwritten(Box<MovedOutput>);

impl MovedOutput {
    fn unwritten(self: Box<Self>, par: &bald_par::Par) -> Option<Unwritten> {
        let md = std::fs::symlink_metadata(&self.output).ok()?;
        // Recheck the seal on failure only. On coarse filesystems even
        // ctime may not distinguish a patch from the preceding rename.
        (md.is_file()
            && bald_input_name::metadata_identity(&md) == self.identity
            && self.changed == Some(bald_input_name::change_time_ns(&md))
            && bald_input_cache_io::output_digest::holds(par, &self.output, self.identity.size, self.digest, None))
        .then_some(Unwritten(self))
    }
}

impl Unwritten {
    fn put_back(self) -> bool {
        rename_new(&self.0.output, &self.0.previous)
    }
}

impl Rollback {
    pub fn put_back(self, par: &bald_par::Par) -> bool {
        self.0.into_inner().and_then(|moved| moved.unwritten(par)).is_some_and(Unwritten::put_back)
    }
}

/// Rename changes ctime, so the file identity alone cannot rule out a
/// same-size rewrite. Keep verified chunks for the patch to update.
pub fn checked(
    par: &bald_par::Par,
    rollback: &Rollback,
    output: &Path,
    recorded: bald_cache_output_identity::CacheOutputIdentity,
    digests: Option<&bald_input_cache_io::output_digest::OutputDigests>,
) -> bool {
    let expected = recorded.identity();
    let Some((digest, previous)) = recorded.digest().zip(previous(output)) else { return false };
    if previous_identity(output) != Some(expected)
        || !bald_input_cache_io::output_digest::holds(par, &previous, expected.size, digest, digests)
        || previous_identity(output) != Some(expected)
    {
        return false;
    }
    if expected.size <= MAX_BYTES {
        return copy(&previous, output, expected);
    }
    rollback.0.with(|noted| {
        if noted.is_some() {
            return false;
        }
        #[cfg(target_os = "linux")]
        let Ok(_change) = bald_output_stage::cleanup::WorkingFileGuard::new() else { return false };
        if !rename_new(&previous, output) {
            return false;
        }
        #[cfg(target_os = "linux")]
        let changed = interrupt::remember(output, &previous);
        #[cfg(not(target_os = "linux"))]
        let changed = std::fs::symlink_metadata(output).ok().map(|md| bald_input_name::change_time_ns(&md));
        *noted =
            Some(Box::new(MovedOutput { output: output.to_owned(), previous, identity: expected, changed, digest }));
        true
    })
}
