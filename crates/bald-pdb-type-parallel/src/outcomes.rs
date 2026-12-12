fn outcome<T>(source: &Source<'_>, result: Result<Option<T>>) -> Result<Option<T>> {
    match result {
        // The scalar merger links without a type server it cannot read,
        // as link.exe does (LNK4099), and names the server in its warning.
        Err(_) if matches!(source.input, Input::Server(_)) => Ok(None),
        result => result.with_context(|| format!("{}: merging CodeView types", source.name)),
    }
}

impl<'a> Buffers<'a> {
    /// Parse and fingerprint every source, or `None` if one is unusable.
    /// Errors take precedence over unusable inputs, in source order.
    fn parse(par: &Par, sources: &'a [Source<'a>]) -> Result<Option<Self>> {
        let workers = rayon::current_num_threads();
        let split = workers > 1
            && sources
                .iter()
                .filter(|source| matches!(source.input, Input::Embedded(bytes) if bytes.len() >= giant::MIN_BYTES))
                .nth(workers - 1)
                .is_none();
        // `map_init`, written in place: parsing a giant stream starts
        // parallel work of its own, so the closure needs a `Par`.
        let mut slots = UninitVec::<Result<Option<SourceBuffers<'a>>>>::new(sources.len());
        let writer = slots.writer();
        par.iter(sources).enumerate().for_each_init_par(Scratch::default, |par, scratch, (at, source)| {
            let parsed = outcome(source, parse_source(par, source, scratch, split));
            // SAFETY: each index is written once, by the job that has it.
            unsafe { writer.write(at, parsed) };
        });
        // SAFETY: `for_each_init_par` returned, so every slot was written.
        let outcomes = unsafe { slots.assume_init() };
        let outcomes: Vec<Option<SourceBuffers<'a>>> = outcomes.into_iter().collect::<Result<_>>()?;
        let Some(sources) = outcomes.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        Ok(Some(Self { sources }))
    }
}
