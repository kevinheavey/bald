{
    let Some(proof) = Proof::read(par, cache.read(), request) else {
        if stats {
            // Creating a Cargo uplift changes the PDB ctime, so the side proof
            // can decline before the destination check sees the extra link.
            #[cfg(unix)]
            if std::iter::once(request.output()).chain(request.options.pdb.as_deref()).any(|path| {
                path.metadata().is_ok_and(|meta| meta.nlink() > 1)
            }) {
                eprintln!("bald: fast relink declined: the output or PDB has other hard links");
                return None;
            }
            eprintln!("bald: fast relink declined: PE side outputs changed or proof unavailable");
        }
        return None;
    };
    proof
}
