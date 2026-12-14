/// Check compiler PDBs that changed while none of the link's modules did:
/// one no module's types are in is another link's, while one that is must
/// only have grown, keeping its GUID and records, as [`load`] requires. A
/// rewritten or damaged one fails, so the link is full, as a fresh link
/// would warn of it (LNK4099) and drop those modules' types.
pub fn unchanged_modules(
    par: &bald_par::Par,
    (reader, info): (&bald_pdb_msf::msf::Reader<'_>, &[u8]),
    changed: &[(&str, &[u8])],
) -> Result<()> {
    let Some(index) = named_stream(info, servers::STREAM.as_bytes())? else {
        return Ok(());
    };
    let stream = reader.stream(par, index)?.context("the PDB's compiler PDB maps are missing")?;
    let directory = servers::parse(stream).context("the PDB's compiler PDB maps are unreadable")?;
    for &(path, bytes) in changed {
        if let Some(entry) = directory.entries().iter().find(|entry| entry.path == path) {
            let (server, prefix) = ServerStreams::read_prefix(par, bytes, entry.counts)?;
            ensure!(server.guid == entry.guid && prefix == Some(entry.digest), "{path} was rewritten, not appended to");
        }
    }
    Ok(())
}
