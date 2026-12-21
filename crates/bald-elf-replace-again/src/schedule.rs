//! Schedule a previously placed object's small byte edit on the calling thread.
use bald_elf_replace_quiet::Signature;
use bald_elf_replace_state::State;
use bald_fast_relink_plan::ForeignChanges;

/// The signature belongs to these exact input bytes. The patch planner still
/// checks it against the owner's current placement record.
pub struct QuietInput {
    data: &'static [u8],
    signature: Signature,
    independent: bool,
}

impl QuietInput {
    pub fn single(changes: &ForeignChanges, state: &State) -> Option<Self> {
        let [input] = changes.files.as_slice() else { return None };
        if state.shared_ownership
            || changes.churn.is_some()
            || input.path != input.cache_path
            || input.data.len() > 64 << 10
        {
            return None;
        }
        let object = state.objects.iter().find(|o| o.key == input.cache_path && o.present.is_none() && o.quiet != 0)?;
        let signature = bald_elf_replace_quiet::signature(input.data)?;
        let independent = object.undefined.is_empty()
            && state.selected_members.is_some()
            && changes.cache.rename.is_none()
            && bald_elf_replace_old::stable(&input.cache_path) == input.cache_path;
        (signature.hash == object.quiet).then_some(Self { data: input.data, signature, independent })
    }

    /// This previously selected command is unchanged. The edited direct
    /// object had no undefined names and the signature covers its symbols.
    pub fn keeps_selection(&self) -> bool {
        self.independent
    }

    pub(super) fn matches(&self, data: &[u8]) -> bool {
        std::ptr::eq(self.data, data)
    }

    pub(super) fn signature(self) -> Signature {
        self.signature
    }
}

/// A small patch can cost more to start on every core than a full
/// link. Give it at most one worker per MiB, and keep a smaller worker
/// budget even when the link has yet to build its first pool.
#[expect(clippy::disallowed_methods, reason = "a root: a re-placing patch builds and installs its own sized pool")]
pub fn sized<R: Send>(
    par: &bald_par::Par,
    output: &std::path::Path,
    run: impl FnOnce(&bald_par::Par) -> R + Send,
) -> R {
    if rayon::current_thread_index().is_some() {
        return run(par);
    }
    let megabytes = std::fs::metadata(output).map_or(usize::MAX, |file| (file.len() >> 20) as usize);
    let workers = megabytes.max(1).min(bald_execution::limit(bald_execution::parallelism()));
    // Before the first pool, Rayon's default can exceed even the
    // process's CPU count. Query the builder without starting that pool.
    let builder = rayon::ThreadPoolBuilder::new();
    let few = workers < builder.get_num_threads();
    match few.then(|| bald_execution::build(builder.num_threads(workers)).ok()).flatten() {
        Some(pool) => bald_par::Par::install(&pool, run),
        None => run(par),
    }
}
