match &placed {
    Ok(()) => {
        spaced.placed(attempt.began.elapsed());
        for warning in &attempt.changes.cache.warnings {
            diagnostics.replay_warning(warning);
        }
    }
    Err(reason) => spaced.refused_for(attempt.began.elapsed(), reason),
}
