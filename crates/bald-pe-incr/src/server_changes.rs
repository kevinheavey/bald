{
    // With nothing of this link's changed (below), a grown compiler PDB is
    // another link's: the image's PDB holds copies of the types its objects
    // name, not references. Godot's MSVC build shares one `vc140.pdb`
    // among all its objects, and its console wrapper, which selects none of
    // an edited library's changed members, linked in full after every edit.
    // It must still only have grown: a fresh link warns of a damaged one and
    // drops its modules' types.
    #[derive(PartialEq, Eq)]
    enum Changes {
        Unchanged,
        RemovalsOnly,
        Selected,
    }
    let changes = if !found.is_empty() {
        Changes::Selected
    } else if removed.is_empty() && gone.is_empty() {
        Changes::Unchanged
    } else {
        Changes::RemovalsOnly
    };
    if !servers.is_empty() && changes != Changes::Selected {
        if changes == Changes::RemovalsOnly {
            return Err(format!("{} changed, but none of its objects", servers[0].0).into());
        }
        if let Some(pdb) = &pdb {
            let grew = || {
                let reader = bald_pdb_msf::msf::Reader::new(pdb.bytes)?;
                let reader = if let Some(file) = pdb.file { reader.with_file(file) } else { reader };
                let info = reader.stream(par, 1)?.ok_or_else(|| anyhow::anyhow!("the PDB has no info stream"))?;
                bald_pdb_incremental_servers::unchanged_modules(par, (&reader, &info), &servers)
            };
            grew().map_err(|error| Miss::from(format!("{error:#}")))?;
        }
    }
    changes == Changes::Unchanged
}
