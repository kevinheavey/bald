//! Replay only COMMONs whose displaced weak definitions can interrupt a DSO.
use bald_dynamic::SharedObject;
use bald_elf_types::{STT_NOTYPE, STT_OBJECT};
use bald_input_types::{DsoId, FileRef, GlobalId};
use bald_resolve_types::{Definition, DynamicSource, PositionalHistory, RANK_UNDEF, Resolution, StrongReference};
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashMap;
#[derive(Clone, Copy)]
enum Event {
    Common(u64),
    Weak,
    Shared(u64),
}
enum State {
    Empty,
    Shared(u64),
    Weak,
    Common(u64),
}
pub fn grow(
    par: &bald_par::Par,
    resolution: &mut Resolution<'_>,
    dsos: &[SharedObject<'_>],
    files: &[FileRef<'_>],
    ranks: bald_layout_dyn_demand::ranks::InputRanks<'_>,
    version_script: Option<&bald_version_script::VersionScript>,
) {
    let mut interrupted: FxHashMap<GlobalId, Vec<(usize, usize, Event)>> = FxHashMap::default();
    for history in &resolution.positional_history {
        if let PositionalHistory::WeakDefinition { global, .. } = *history
            && matches!(resolution.globals[global.index()].def, Definition::Common { .. })
        {
            interrupted.entry(global).or_default();
        }
    }
    let mut bound = Vec::new();
    // Few of millions of globals are COMMON.
    let commons: Vec<usize> = (par.iter(&resolution.globals).enumerate().with_min_len(1 << 14))
        .filter(|(_, global)| matches!(global.def, Definition::Common { .. }))
        .map(|(index, _)| index)
        .collect();
    for index in commons {
        let global = &mut resolution.globals[index];
        let name = global.name();
        let Definition::Common { size, align } = &mut global.def else {
            continue;
        };
        // The library's code may rely on its definition's alignment, which
        // its address implies, as for a copy relocation (GNU ld PR 757).
        for dso in dsos {
            if let Some(symbol) = dso.definition(name).filter(|symbol| dso.enlarges_common(symbol)) {
                *align = (*align).max(dso.copy_alignment(symbol));
            }
        }
        let common = *size;
        let events = interrupted.get_mut(&GlobalId::from_usize_unchecked(index));
        if let Some(events) = events {
            for (index, dso) in dsos.iter().enumerate() {
                if let Some(symbol) = dso.definition(name) {
                    events.push((ranks.dsos.0.get(index).copied().unwrap_or(index), 0, Event::Shared(symbol.size)));
                }
            }
        } else {
            for dso in dsos {
                if let Some(symbol) = dso.definition(name) {
                    *size = (*size).max(symbol.size);
                }
            }
            // A shared library's initialized definition is the symbol's
            // storage, as in GNU ld and mold, rather than a COMMON copy
            // allocated in this output (LLD #73693). Unless it is smaller:
            // the objects write to all of the COMMON they were compiled for.
            // One that the version script makes local is this output's own,
            // and so is one that it names: LLD assigns a version only to the
            // output's symbols, and refuses a name it has no symbol for.
            if global.visibility() == 0
                && let Some((provider, symbol)) = (dsos.iter().enumerate())
                    .find_map(|(provider, dso)| Some((provider, dso.definition(name)?)))
                    .filter(|(provider, symbol)| symbol.size >= common && dsos[*provider].displaces_common(symbol))
                && version_script.is_none_or(|script| script.classify(name).is_some() && !script.lists(name))
            {
                let id = GlobalId::from_usize_unchecked(index);
                global.def = Definition::Dynamic {
                    source: DynamicSource::provider(DsoId::from_usize_unchecked(provider)),
                    sym_type: if symbol.sym_type == STT_NOTYPE { STT_OBJECT } else { symbol.import_type() },
                    size: symbol.size,
                    weak: false,
                };
                global.rank = RANK_UNDEF;
                // The output names the variable even if no section refers to
                // it, so it needs the library.
                if global.strong_reference().is_none() {
                    global.set_strong_ref(Some(StrongReference::Expression));
                }
                bound.push(id);
            }
        }
    }
    for id in bound {
        resolution.positional_history.push(PositionalHistory::CommonDefinition { global: id, copy_alignment: 0 });
        resolution.strong_dynamic_references.push(id);
    }
    if interrupted.is_empty() {
        return;
    }
    for (file_index, file) in files.iter().enumerate() {
        let at = ranks.files.0.get(file_index).copied().unwrap_or(file_index);
        for (symbol, id) in file.symbols[file.first_global..].iter().zip(resolution.file_globals[file_index].iter()) {
            let Some(events) = interrupted.get_mut(id) else {
                continue;
            };
            if symbol.is_common() {
                events.push((at, 1, Event::Common(symbol.st_size)));
            } else if !symbol.is_undef() && symbol.binding() == bald_elf_types::STB_WEAK {
                events.push((at, 1, Event::Weak));
            }
        }
    }
    for (id, mut events) in interrupted {
        events.sort_by_key(|&(at, within, _)| (at, within));
        let mut state = State::Empty;
        for (_, _, event) in events {
            state = match (state, event) {
                (State::Empty, Event::Shared(size)) => State::Shared(size),
                (State::Common(old), Event::Shared(size) | Event::Common(size)) => State::Common(old.max(size)),
                (State::Shared(old), Event::Common(size)) => State::Common(old.max(size)),
                (State::Weak | State::Empty, Event::Common(size)) => State::Common(size),
                (State::Empty | State::Shared(_), Event::Weak) => State::Weak,
                (old, Event::Shared(_) | Event::Weak) => old,
            };
        }
        if let State::Common(size) = state
            && let Definition::Common { size: output, .. } = &mut resolution.globals[id.index()].def
        {
            *output = size;
        }
    }
}
