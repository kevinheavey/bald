//! Which facts about its shared libraries a finished link may have used, said to the cache that keeps
//! the libraries' interfaces.
use bald_dso_interface::Detail;
use bald_dso_interface_record::{refuses, says};
use bald_elf_types::Arch;
use bald_input_cache_state::{CacheRecorder, note_miss};
use bald_input_types::{FileRef, GlobalId};
use bald_layout_types::Layout;
use bald_resolve_types::{Definition, Resolution};
use std::path::Path;

/// Say what this link may have read of its libraries. Without this word the next link takes any change
/// to a library for a change to the output.
pub fn note(cache: CacheRecorder<'_>, layout: &Layout<'_>, files: &[FileRef<'_>], resolution: &Resolution<'_>) {
    if cache.is_enabled() && layout.dynamic.info.is_some() {
        say(cache, &says(detail(layout, files, resolution)));
    }
}

/// Say that a shared library's bytes became part of the output as they are.
#[cold]
pub fn note_raw(cache: CacheRecorder<'_>, data: &[u8]) {
    if bald_dso_interface_record::is_shared_object(data) {
        say(cache, &refuses());
    }
}

fn say(cache: CacheRecorder<'_>, word: &[u8]) {
    // Both words are ASCII.
    if let Ok(word) = std::str::from_utf8(word) {
        note_miss(cache, Path::new(word));
    }
}

/// [`Detail::Ordinary`] only if nothing read the size of a library's function, or the whole alignment of
/// a symbol. A SIZE relocation does, which the cache finds in the objects itself on these machines;
/// others may have more relocations or scans of their own.
fn detail(layout: &Layout<'_>, files: &[FileRef<'_>], resolution: &Resolution<'_>) -> Detail {
    if !matches!(layout.target.arch, Arch::X86_64 | Arch::Aarch64 | Arch::Riscv64)
        // A script's or `--defsym`'s symbol keeps the size of the library's that it replaces.
        || !resolution.original_script_defs.is_empty()
        || !resolution.discarded_dynamic_sizes.is_empty()
    {
        return Detail::All;
    }
    // A COMMON symbol takes the size and alignment of a library's definition, or a warning tells of them.
    let commons = |file: &FileRef<'_>| {
        file.symbol_features.commons().unwrap_or_else(|| file.symbols.iter().any(|symbol| symbol.is_common()))
    };
    // A definition without a size of its own takes the size of an earlier library's.
    let sized = |id: &GlobalId| match resolution.globals[id.index()].def {
        Definition::Section(home) => files[home.file.index()].symbols[home.sym.index()].st_size != 0,
        Definition::Common { .. } => false,
        Definition::LinkerDefined
        | Definition::Absolute { .. }
        | Definition::WeakUndef
        | Definition::DeferredUndef
        | Definition::Dynamic { .. }
        | Definition::DiscardedCommon { .. } => true,
    };
    let info = layout.dynamic.info.as_ref();
    let own = info.is_none_or(|info| info.metadata.dynsym_undef_overrides.keys().all(sized));
    if own && !files.iter().any(commons) { Detail::Ordinary } else { Detail::All }
}
