//! Names a version script lists, which a link must define.
use bald_elf_replace::Changed;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use rustc_hash::FxHashSet;

/// With `--no-undefined-version`, LLD's default, each name the version
/// script spells out must be defined, or the link fails.
pub fn kept(
    par: &bald_par::Par,
    changed: &[Changed<'_>],
    elf: &bald_args_elf::ElfArgs,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
) -> Result<(), String> {
    let Some(script) = elf.dynamic.version_script.as_ref().filter(|_| elf.dynamic.no_undefined_version) else {
        return Ok(());
    };
    let mut dropped: FxHashSet<&[u8]> = FxHashSet::default();
    // A definition that lost or was collected can be absent from the
    // image. Patches retain its spelling, the first link only its key.
    let mut cached = FxHashSet::default();
    for c in changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none()) {
        dropped.extend(c.old.globals.keys().map(Vec::as_slice));
        if let Some(record) = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == c.key)) {
            let names = record.names.iter().map(|name| &name.name).chain(&record.spare);
            for name in names {
                if !dropped.contains(name.as_slice()) && script.exact_global_node(name).is_some() {
                    dropped.insert(name);
                }
            }
        } else if let Some(entry) = bald_elf_replace_old::recorded(par, shelf.loaded, &c.key) {
            let definitions = entry
                .meta()
                .iter()
                .filter(|m| m.flags & (1 << 20 | bald_input_types::GsymMeta::REPLACE_FULL_LINK) != 0);
            cached.extend(definitions.map(|m| (m.len, m.h, m.c)));
        }
    }
    if let Some(longest) = cached.iter().map(|&(len, ..)| len as usize).max() {
        // Only the literal global spellings matter here. Looking up
        // which version owns each of a large dylib's exports is costly.
        let patterns = script.nodes().iter().flat_map(|node| node.patterns(false, false));
        let exact = patterns.filter_map(|pattern| pattern.exact_name());
        dropped.extend(
            exact.filter(|name| name.len() <= longest && cached.contains(&bald_input_name::name_key(shelf.keys, name))),
        );
    }
    for c in changed {
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            if symbol.binding() != STB_LOCAL && symbol.shndx != u32::from(SHN_UNDEF) {
                dropped.remove(c.object.symbol_name(i));
            }
        }
    }
    let base = |name: &[u8]| name.split(|&byte| byte == b'@').next().is_some_and(|base| script.lists(base));
    match dropped.into_iter().find(|name| base(name)) {
        Some(name) => Err(format!("{} goes, which the version script lists", String::from_utf8_lossy(name))),
        None => Ok(()),
    }
}
