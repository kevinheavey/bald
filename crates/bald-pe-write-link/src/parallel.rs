use anyhow::Result;
/// Keep PDB callbacks on this thread; image tasks use the supplied Rayon pool.
pub fn alongside_image<T>(
    par: &bald_par::Par,
    image: impl FnOnce(&bald_par::Par) -> Result<()> + Send,
    pdb: impl FnOnce() -> Result<T>,
) -> Result<T> {
    let mut image_result = Ok(());
    let pdb_result = par.in_place_scope(|_, scope| {
        scope.spawn(|par, _| image_result = image(par));
        pdb()
    });
    // Match the serial path's error precedence even if writing fails first.
    let pdb = pdb_result?;
    image_result?;
    Ok(pdb)
}
