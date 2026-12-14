{
    if let Some(loaded) = stored {
        let refreshed = refresh::Refreshed::update(path, loaded, pending.code_root, pending.generation)?;
        if let Some(identity) = out_stat {
            refreshed.stamp(identity)?;
        }
    }
    Ok(())
}
