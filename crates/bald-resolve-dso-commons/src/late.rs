//! GNU ld reads the libraries it loads for DT_NEEDED entries after every
//! input on the line (ldelf.c's `ldelf_handle_dt_needed`), and reloads an
//! --as-needed library it dropped at its position when a kept one needs
//! it. A strong data definition there still meets regular COMMON storage:
//! bss-like data enlarges it (binutils PR 13250), and initialized data
//! would displace it, which a library missing from the line cannot do.
use bald_dynamic::SharedObject;
use bald_input_types::FileRef;
use bald_layout_dyn_common::needed::{NeededLibraries, kept_by_selection};
use bald_resolve_types::{Definition, Resolution};

pub fn enlarge(
    par: &bald_par::Par,
    resolution: &mut Resolution<'_>,
    dsos: &[SharedObject<'_>],
    files: &[FileRef<'_>],
    ranks: bald_layout_dyn_demand::ranks::InputRanks<'_>,
    needed: &NeededLibraries<'_>,
) -> anyhow::Result<()> {
    let dropped = |dso: &SharedObject<'_>| dso.as_needed && !dso.indirect;
    if needed.line.is_empty() || (needed.libraries.is_empty() && !dsos.iter().any(dropped)) {
        return Ok(());
    }
    // Only default-visibility COMMON that some late candidate defines as
    // strong data can change; most links have none and stop here.
    let candidates = dsos.iter().filter(|dso| dropped(dso)).chain(&needed.libraries);
    let candidates: Vec<_> = candidates.collect();
    let defines = |dso: &SharedObject<'_>, name: &[u8]| dso.definition(name).is_some_and(|s| dso.enlarges_common(s));
    let targets: Vec<usize> = (resolution.globals.iter().enumerate())
        .filter(|(_, global)| matches!(global.def, Definition::Common { .. }) && global.visibility() == 0)
        .filter(|(_, global)| candidates.iter().any(|dso| defines(dso, global.name())))
        .map(|(index, _)| index)
        .collect();
    if targets.is_empty() {
        return Ok(());
    }
    let used = if dsos.iter().any(dropped) {
        super::replay::selection(par, files, dsos, resolution, ranks)?.used_dsos
    } else {
        Default::default()
    };
    let kept = kept_by_selection(dsos, &used, needed);
    let kept_libraries = kept.as_ref().map(|kept| kept.libraries());
    // Line libraries GNU ld kept at their position were already replayed.
    let late_line: Vec<&SharedObject<'_>> = match &kept_libraries {
        Some(libraries) => (dsos.iter().enumerate())
            .filter(|&(index, dso)| {
                dropped(dso)
                    && !used.contains(&bald_input_types::DsoId::from_usize_unchecked(index))
                    && libraries.iter().any(|kept| std::ptr::eq(*kept, dso))
            })
            .map(|(_, dso)| dso)
            .collect(),
        None => Vec::new(),
    };
    let loaded: Vec<&SharedObject<'_>> = match &kept {
        Some(kept) => (needed.libraries.iter().enumerate())
            .filter(|&(index, _)| kept.keeps_loaded(index))
            .map(|(_, dso)| dso)
            .collect(),
        None => needed.libraries.iter().collect(),
    };
    for index in targets {
        let global = &mut resolution.globals[index];
        let name = global.name();
        let Definition::Common { size, align } = &mut global.def else { continue };
        for (dso, on_line) in late_line.iter().map(|dso| (dso, true)).chain(loaded.iter().map(|dso| (dso, false))) {
            let Some(symbol) = dso.definition(name).filter(|symbol| dso.enlarges_common(symbol)) else { continue };
            if dso.displaces_common(symbol) {
                if on_line {
                    continue;
                }
                return Err(bald_error::resolution(format!(
                    "undefined reference to symbol `{}`: DSO missing from command line",
                    String::from_utf8_lossy(name)
                )));
            }
            *size = (*size).max(symbol.size);
            *align = (*align).max(dso.copy_alignment(symbol));
        }
    }
    Ok(())
}
