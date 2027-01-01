fn execute(out: &mut Vec<u8>, _: usize, par: &Par, level: u8, data: &[u8], ids: &[Id], entries: Vec<Entry>) {
    let session = bald_relink_reuse::Session::new(entries);
    let stream = output::reuse::Cache::replay(par, data, level, &session);
    blob(out, &stream);
    session.emit(out, ids);
}
