{
    users.retain(|&(_, file)| linked.contains(file) || changed.contains(file));
    par.sort_unstable(&mut users);
    users.dedup();
    let (mut live, mut read, mut most): (FxHashSet<_>, _, _) =
        (FxHashSet::default(), FxHashSet::default(), 4);
    loop {
        let pending = users.chunk_by(|a, b| a.0 == b.0).filter(|group| !live.contains(group[0].0));
        let files: FxHashSet<_> = pending
            .flat_map(|group| group.iter().map(|&(_, file)| file).filter(|file| !read.contains(file)).take(most))
            .collect();
        if files.is_empty() {
            break;
        }
        let unchanged = files.iter().filter(|file| !changed.contains(*file));
        let tables =
            self.tables_of(par, &self.read(par, unchanged.map(|file| ((*file).to_owned(), false)).collect()));
        live.extend(tables.live_references(par, names, skip, (self.state, self.loaded, Some(kept)))?);
        read.extend(files);
        most *= 4;
    }
    live
}
