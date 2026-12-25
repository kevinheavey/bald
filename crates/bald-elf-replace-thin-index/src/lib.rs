//! Whether a thin archive's index still tells what its members define.
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use rustc_hash::{FxHashMap, FxHashSet};

/// GNU ld loads an archive member only for a name that the archive's index
/// gives. A thin archive's index is as old as the last `ar`, whatever its
/// members have come to define since: fail where a changed member defines a
/// new name that the index lacks.
pub fn covers(shelf: &Shelf<'_, '_, '_>, changed: &[Changed<'_>]) -> Result<(), String> {
    let thin =
        shelf.loaded.index.iter().filter(|(_, entry)| entry.nsyms == 0 && entry.patch().starts_with(b"BELFTHIN"));
    let mut thin = thin.filter_map(|(key, _)| std::str::from_utf8(key).ok()).peekable();
    if thin.peek().is_none() {
        return Ok(());
    }
    // A thin archive's member is recorded by its own path.
    let mut gained: FxHashMap<&str, FxHashSet<&[u8]>> = FxHashMap::default();
    for c in changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none()) {
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            let name = c.object.symbol_name(i);
            if symbol.binding() != STB_LOCAL
                && symbol.shndx != u32::from(SHN_UNDEF)
                && !c.old.globals.contains_key(name)
            {
                gained.entry(&c.key).or_default().insert(name);
            }
        }
    }
    if gained.is_empty() {
        return Ok(());
    }
    for path in thin {
        let (now, data) = shelf.others.mapped(shelf.others.now(path));
        let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
        let directory = std::path::Path::new(&now).parent().unwrap_or(std::path::Path::new(""));
        let mut names: FxHashSet<&[u8]> = FxHashSet::default();
        let whole = bald_ar::thin_members(data, |member, _| {
            let member = std::str::from_utf8(member)
                .ok()
                .and_then(|member| directory.join(member).into_os_string().into_string().ok());
            if let Some(gained) = member.and_then(|member| gained.get(bald_elf_replace_old::stable(&member).as_str())) {
                names.extend(gained);
            }
        });
        whole.ok_or_else(|| format!("{path} is malformed"))?;
        if names.is_empty() {
            continue;
        }
        for (name, _) in bald_ar::gnu_symbols(data).into_iter().flatten() {
            if names.remove(name) && names.is_empty() {
                break;
            }
        }
        if let Some(name) = names.into_iter().min() {
            let name = String::from_utf8_lossy(name);
            return Err(format!("{name} is not in {path}'s index, by which GNU ld selects"));
        }
    }
    Ok(())
}
