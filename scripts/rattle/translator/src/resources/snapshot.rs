//! A projected crate still resolves literal resource names relative to
//! its source tree. Keep a private root per projection. Copy only referenced
//! files, never an entire Cargo registry entry or workspace.
use super::{Package, Path, Result, Sites, Visit, ensure, fs, reports, resolve};

pub fn verify(p: &Package) -> Result<()> {
    for (file, hash) in &p.resource_digests {
        ensure!(
            file.canonicalize()? == *file && reports::digest(file)? == *hash,
            "projection resource changed: {}",
            file.display()
        );
    }
    Ok(())
}

pub fn snapshot(p: &Package, dest: &Path) -> Result<Package> {
    verify(p)?;
    let mut projected = p.clone();
    projected.cargo_source.get_or_insert_with(|| p.src.clone());
    let Some(base) = &p.resource_root else {
        crate::emit::copy(&p.src, dest)?;
        projected.src = dest.into();
        return Ok(projected);
    };
    let base = base.canonicalize()?;
    let source = p.src.canonicalize()?;
    let name = source.strip_prefix(&base)?;
    ensure!(!dest.try_exists()?, "projection root already in use");
    let copy = dest.join(name);
    if copy != dest {
        fs::create_dir_all(copy.parent().unwrap())?;
    }
    crate::emit::copy(&source, &copy)?;
    let dest = dest.canonicalize()?;
    let mut files = vec![];
    crate::specialize::files(&source, &mut files)?;
    files.sort();
    for file in files {
        let text = fs::read_to_string(&file)?;
        if !text.contains("..") || !(text.contains("include_str") || text.contains("include_bytes")) {
            continue;
        }
        let mut sites = Sites::default();
        sites.visit_file(&syn::parse_file(&text)?);
        for site in sites.0 {
            let dir = file.parent().unwrap().strip_prefix(&source)?;
            let (path, _) = resolve(&base, &source, dir, &site.literal.value())?;
            if path.starts_with(&source) || !path.try_exists()? {
                continue;
            }
            ensure!(path.is_file() && path.canonicalize()? == path, "invalid projection resource");
            let new = dest.join(path.strip_prefix(&base)?);
            if projected.resource_digests.contains_key(&new) {
                continue;
            }
            let bytes = fs::read(&path)?;
            let digest = reports::digest_bytes(&bytes);
            fs::create_dir_all(new.parent().unwrap())?;
            fs::write(&new, bytes)?;
            if let Some(previous) = projected.resource_digests.insert(path, digest.clone()) {
                ensure!(previous == digest, "projection input changed between snapshots");
            }
            projected.resource_digests.insert(new, digest);
        }
    }
    projected.src = copy.canonicalize()?;
    projected.resource_root = Some(dest);
    verify(&projected)?;
    Ok(projected)
}
