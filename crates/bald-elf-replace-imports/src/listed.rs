//! Names a version script lists, which a link must define.
use bald_elf_replace::Changed;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use rustc_hash::FxHashSet;

/// With `--no-undefined-version`, LLD's default, each name the version
/// script spells out must be defined, or the link fails.
pub fn kept(changed: &[Changed<'_>], elf: &bald_args_elf::ElfArgs) -> Result<(), String> {
    let Some(script) = elf.dynamic.version_script.as_ref().filter(|_| elf.dynamic.no_undefined_version) else {
        return Ok(());
    };
    let mut dropped: FxHashSet<&[u8]> = FxHashSet::default();
    for c in changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none()) {
        dropped.extend(c.old.globals.keys().map(Vec::as_slice));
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
