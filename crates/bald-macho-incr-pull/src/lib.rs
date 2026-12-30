use bald_input_load::InputContext;
use bald_macho_incr_changed::Changed;
use bald_macho_incr_changed::by_name::ByName;
use bald_macho_incr_state::StateView;

/// Recorded objects `indices`, as this link reads them: objects that did
/// not change but that the changed ones now need more of, such as
/// definitions dead stripping left out before. Each archive is mapped and
/// parsed once.
pub fn load_objects(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    state: &StateView<'_>,
    indices: &[usize],
    renamed: &[(String, String)],
) -> Result<Vec<Changed>, String> {
    let map = |path: &str| -> Result<&'static [u8], String> {
        let file = std::fs::File::open(context.resolve(std::path::Path::new(path)))
            .map_err(|_| format!("{path} cannot be read"))?;
        // SAFETY: a read-only view of an input, as every link takes.
        let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|_| format!("{path} cannot be read"))?;
        Ok(&Box::leak(Box::new(map))[..])
    };
    let mut archives: rustc_hash::FxHashMap<String, rustc_hash::FxHashMap<String, Option<&'static [u8]>>> =
        rustc_hash::FxHashMap::default();
    let mut loaded = Vec::with_capacity(indices.len());
    let renames = ByName::new(renamed.len(), |at| renamed[at].0.as_str());
    for &index in indices {
        let recorded = state.object_name(index);
        let name = renames.first(recorded).map_or(recorded, |at| renamed[at].1.as_str()).to_owned();
        let member = bald_input_file_name::archive_member(&name);
        let Some((archive, _)) = member else {
            loaded.push(Changed { index, data: map(&name)?, name });
            continue;
        };
        if !archives.contains_key(archive) {
            let data = map(archive)?;
            let path: &'static str = Box::leak(archive.to_owned().into_boxed_str());
            let members = bald_input_archive::parse_archive::<false>(par, context, path, data)
                .map_err(|_| format!("{archive} does not parse"))?;
            // Each member's bytes, as a slice of the mapping, which lives on.
            // Of members that share a name, the one that was linked is unknown.
            let mut by_name = rustc_hash::FxHashMap::default();
            for member in &members {
                let start = (member.data.as_ptr() as usize).checked_sub(data.as_ptr() as usize);
                let bytes = start.and_then(|start| data.get(start..start + member.data.len()));
                by_name.entry(member.name.to_owned()).and_modify(|bytes| *bytes = None).or_insert(bytes);
            }
            archives.insert(archive.to_owned(), by_name);
        }
        let found = archives[archive].get(&name).ok_or_else(|| format!("{name} is no longer in its archive"))?;
        let data = found.ok_or_else(|| format!("{name} names several members of its archive"))?;
        loaded.push(Changed { index, name, data });
    }
    Ok(loaded)
}

/// Declines a closure of `changed` bytes, of the image's `all`, that is
/// too large for a patch to beat a full link.
pub fn costed(changed: u64, all: u64) -> Result<(), bald_relink_reason::Decline> {
    if bald_performance_policy::macho::PRODUCTION.incremental_patch_pays(changed, all) {
        return Ok(());
    }
    Err(bald_relink_reason::Decline::new(
        bald_relink_reason::Kind::Performance,
        format!("the dependency closure changes {changed} of {all} object bytes, more than a patch pays for"),
    ))
}

/// Declines a closure whose rounds have placed `symbols` between them, for
/// an image of `total`. Dead objects that refer to one another in a chain
/// come to life one a round, and each round places all before them again.
/// Sixteen rounds of the most symbols a patch pays for always go on.
pub fn rounds_pay(symbols: u64, total: u64) -> Result<(), bald_relink_reason::Decline> {
    if bald_performance_policy::macho::PRODUCTION.incremental_patch_pays_symbols(symbols / 16, total) {
        return Ok(());
    }
    Err(bald_relink_reason::Decline::new(
        bald_relink_reason::Kind::Performance,
        format!("the rounds of the dependency closure placed {symbols} symbols, more than a patch pays for"),
    ))
}
