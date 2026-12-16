#[inline(always)]
fn matches_target(target: Target, found: Option<Target>) -> bool {
    found.is_none_or(|found| found == target)
}

impl LibrarySearch<'_> {
    /// Explicit paths precede lazy GNU defaults, including for script INPUTs.
    pub fn all_dirs(&self, context: &InputContext<'_>) -> impl Iterator<Item = &PathBuf> {
        self.dirs
            .iter()
            .chain(std::iter::once_with(move || self.defaults(context)).flatten().flat_map(|search| search.dirs.iter()))
    }

    /// Probe a candidate for a script's `INPUT`/`GROUP` name: GNU ld skips
    /// one built for another target and searches on, as for `-l`.
    pub fn probe_script_input(
        &self,
        par: &bald_par::Par,
        context: &InputContext<'_>,
        path: PathBuf,
        name: &Path,
    ) -> Result<PathBuf, PathBuf> {
        if context.lld() {
            return probe(context, path);
        }
        self.probe_compatible_for(par, context, path, format_args!("{}", name.display()))
    }

    /// Resolve a relative script input, returning whether we reached
    /// the library directories. Leave a failed search at the direct
    /// path for the caller's normal missing-input diagnostic.
    #[inline(always)]
    pub fn search_script_input(
        &self,
        par: &bald_par::Par,
        context: &InputContext<'_>,
        name: &Path,
        local: PathBuf,
        direct: PathBuf,
    ) -> (PathBuf, bool) {
        let probe = |candidate| self.probe_script_input(par, context, candidate, name);
        let mut searched = false;
        let path = probe(local).or_else(|_| probe(direct.clone())).unwrap_or_else(|_| {
            searched = true;
            (self.all_dirs(context).map(|dir| match context.lld() {
                true => dir.join(name),
                false => crate::gnu_candidate_path(dir, name.as_os_str()),
            }))
            .find_map(|candidate| probe(candidate).ok())
            .unwrap_or(direct)
        });
        (path, searched)
    }
}
