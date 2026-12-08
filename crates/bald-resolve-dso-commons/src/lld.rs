//! Replay only COMMONs whose displaced weak definitions can interrupt a DSO.
use bald_dynamic::SharedObject;
use bald_elf_types::{STT_NOTYPE, STT_OBJECT};
use bald_global_record::{Definition, DynamicSource, PositionalHistory, RANK_UNDEF};
use bald_input_types::{DsoId, FileRef, GlobalId};
use bald_resolve_types::Resolution;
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
    resolution: &mut Resolution<'_>,
    dsos: &[SharedObject<'_>],
    files: &[FileRef<'_>],
    (file_positions, dso_positions, arrivals): (&[usize], &[usize], Option<&[u32]>),
) {
    let mut interrupted: FxHashMap<GlobalId, Vec<(usize, usize, Event)>> = FxHashMap::default();
    for history in &resolution.positional_history {
        if let PositionalHistory::WeakDefinition { global, .. } = *history
            && matches!(resolution.globals.at(global.index()).def(), Definition::Common { .. })
        {
            interrupted.entry(global).or_default();
        }
    }
    let mut bound = Vec::new();
    for (index, mut global) in resolution.globals.iter_mut().enumerate() {
        let name = global.name();
        let Definition::Common { size: common_size, mut align } = global.def() else {
            continue;
        };
        let mut size = common_size;
        // The library's code may rely on its definition's alignment, which
        // its address implies, as for a copy relocation (GNU ld PR 757).
        for dso in dsos {
            if let Some(symbol) = dso.definition(name).filter(|symbol| dso.enlarges_common(symbol)) {
                align = align.max(dso.copy_alignment(symbol));
            }
        }
        let events = interrupted.get_mut(&GlobalId::from_usize_unchecked(index));
        if let Some(events) = events {
            for (index, dso) in dsos.iter().enumerate() {
                if let Some(symbol) = dso.definition(name) {
                    events.push((
                        super::replay::position(dso_positions.get(index).copied().unwrap_or(index), arrivals),
                        0,
                        Event::Shared(symbol.size),
                    ));
                }
            }
            global.set_def(Definition::Common { size, align });
        } else {
            for dso in dsos {
                if let Some(symbol) = dso.definition(name) {
                    size = size.max(symbol.size);
                }
            }
            global.set_def(Definition::Common { size, align });
            // A shared library's initialized definition is the symbol's
            // storage, as in GNU ld and mold, rather than a COMMON copy
            // allocated in this output (LLD #73693).
            if global.visibility() == 0
                && let Some((provider, symbol)) = (dsos.iter().enumerate())
                    .find_map(|(provider, dso)| Some((provider, dso.definition(name)?)))
                    .filter(|(provider, symbol)| dsos[*provider].displaces_common(symbol))
            {
                let id = GlobalId::from_usize_unchecked(index);
                global.set_def(Definition::Dynamic {
                    source: DynamicSource::provider(DsoId::from_usize_unchecked(provider)),
                    sym_type: if symbol.sym_type == STT_NOTYPE { STT_OBJECT } else { symbol.import_type() },
                    size: symbol.size,
                    weak: false,
                });
                global.set_rank(RANK_UNDEF);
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
        let at = super::replay::position(file_positions.get(file_index).copied().unwrap_or(file_index), arrivals);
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
            && let Definition::Common { align, .. } = resolution.globals.at(id.index()).def()
        {
            resolution.globals.at_mut(id.index()).set_def(Definition::Common { size, align });
        }
    }
}
