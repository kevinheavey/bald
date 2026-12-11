use anyhow::Result;
/// Keep PDB callbacks on this thread; image tasks use the supplied Rayon pool.
pub fn alongside_image<T>(image: impl FnOnce() -> Result<()> + Send, pdb: impl FnOnce() -> Result<T>) -> Result<T> {
    bald_par::temp_root(|par| alongside_image_in(par, image, pdb))
}

/// [`alongside_image`], with the caller's `par`.
pub(crate) fn alongside_image_in<T>(
    par: &bald_par::Par,
    image: impl FnOnce() -> Result<()> + Send,
    pdb: impl FnOnce() -> Result<T>,
) -> Result<T> {
    let mut image_result = Ok(());
    let pdb_result = par.in_place_scope(|_, scope| {
        scope.spawn(|_, _| image_result = image());
        pdb()
    });
    // Match the serial path's error precedence even if writing fails first.
    let pdb = pdb_result?;
    image_result?;
    Ok(pdb)
}
