for path in &drifted {
    let kept = (sealed.then(|| maps.iter().find(|(p, _)| p == path))).flatten().and_then(|(_, a)| a.bytes());
    let holds = kept.is_some_and(|kept| std::fs::read(path).is_ok_and(|now| now == kept));
    // GUID and age survive edits elsewhere in the PDB. Only accept
    // this proof when the build tool re-dated both outputs together.
    let redated_pdb = || {
        request.options.pdb.as_ref() == Some(path)
            && dated.is_some_and(|time| {
                bald_output_stat::stat_output(path).is_some_and(|stat| stat.identity.mtime_ns == time)
            })
            && pdb_names_image(request.output(), path)
    };
    if !holds && !redated_pdb() {
        return None;
    }
}
