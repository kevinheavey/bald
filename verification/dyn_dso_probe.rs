// Exercise the public demand builders and requirement checker using Bald's own name index.
#[path = "../crates/bald-test-support-resolution/src/lib.rs"]
mod fixture;
use bald_args_diagnostics::Diagnostics;
use bald_dso_selection_policy::{collect_nonpositional_common, forced, order::InputOrder, required};
use bald_dynamic::SharedObject;
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::{DsoId, InputSymbolId};
use bald_layout_dyn_common::groups::InputBoundary;
use bald_layout_dyn_demand::Demand;
use bald_layout_dyn_demand::{
    DemandState, RegularEvent, RegularSchedule,
    ranks::{DsoRanks, FileRanks, InputRanks},
};
use bald_layout_dyn_loader::defined_by;
use bald_resolve_types::{
    Definition, DynamicSource, NSHARDS, NameIndex, PositionalHistory, Resolution, Shard, StrongReference, intern_extra,
};
use bald_script_name::Name;
use rayon::iter::ParallelIterator;
// APPLY_EVENTS

fn fixture(storage: &LinkStorage) -> Resolution<'_> {
    Resolution {
        shards: NameIndex::new((0..NSHARDS).map(|_| Shard::new_in(ArenaAlloc::new(storage))).collect(), None),
        ..fixture::empty_resolution(storage.name_hash().keys(), vec![])
    }
}

fn definition(k: usize) -> Definition {
    match k {
        1 => Definition::WeakUndef,
        2 => Definition::DeferredUndef,
        3 => Definition::Section(InputSymbolId::from_usize_unchecked(2, 0)),
        4 => Definition::Common { size: 8, align: 8 },
        5 => Definition::LinkerDefined,
        6 => Definition::Absolute { value: 9, size: 1, sym_type: 1, version_name: false },
        7 => Definition::DiscardedCommon { size: 8 },
        _ => Definition::Dynamic {
            source: if k == 9 {
                DynamicSource::provider(DsoId::from_usize_unchecked(0))
            } else {
                DynamicSource::UNRESOLVED
            },
            sym_type: 1,
            size: 8,
            weak: false,
        },
    }
}

fn main() {
    let image = std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    bald_par::Par::enter(|par| {
        let storage = LinkStorage::new();
        let keys = storage.name_hash().keys();
        let mut lib = SharedObject::parse(par, &storage, "source.so".into(), "source.so", &image, true).unwrap();
        let mut res = fixture(&storage);
        let wrapper = intern_extra(&mut res.shards, &mut res.globals, keys, b"__wrap_x");
        let root = b"x".as_slice();
        let args = [Name::from("x"), Name::from("x")];
        let names: Vec<_> = ["x", "lost", "x", "__ehdr_start"].into_iter().map(String::from).collect();
        let diag = Diagnostics::default();
        for k in 0..10 {
            if k != 0 {
                for n in [root, b"__ehdr_start".as_slice()] {
                    let id = intern_extra(&mut res.shards, &mut res.globals, keys, n);
                    res.globals[id.index()].def = definition(k);
                }
            }
            for bits in 0usize..256 {
                let bit = |i: usize| bits & (1 << i) != 0;
                let positional = bit(0);
                let forced = bit(1);
                let arch = bit(2);
                let wrapped = bit(3);
                res.globals[wrapper.index()].rank = u8::from(wrapped);
                if k != 0 {
                    let id = res.lookup_idx(root).unwrap();
                    res.globals[id.index()].set_strong_ref(if forced { Some(StrongReference::Forced) } else { None });
                }
                let file = [0, 0, if bit(4) { 6 } else { 1 }];
                let dso = [if bit(5) { 5 } else { 1 }];
                let ranks = InputRanks {
                    files: FileRanks(if bit(6) { &[] } else { &file }),
                    dsos: DsoRanks(if bit(7) { &[] } else { &dso }),
                };
                let order = InputOrder { positional, ranks };
                lib.archive_mode = arch.then_some(false);
                let ds = std::slice::from_ref(&lib);
                let mut state = DemandState::default();
                let mut schedule = RegularSchedule::default();
                forced::requested_demands(&args, ds, &res, order, (&mut state, &mut schedule));
                forced::archive_demands(ds, &res, order, &mut state);
                assert!(schedule.events.iter().all(|e| matches!(e, (0, RegularEvent::Demand(b"x", false)))));
                let d = state.unresolved.get(root);
                let (a, b) = (d.is_some_and(|d| d.archive), d.is_some_and(|d| d.regular));
                let err = required::check(&names, &res, bit(6), |name| bit(7) && lib.defs.contains_key(name), &diag)
                    .unwrap_err();
                let missing = err
                    .lines()
                    .map(|s| match s {
                        "required symbol `x' not defined" => "1",
                        "required symbol `lost' not defined" => "2",
                        "required symbol `__ehdr_start' not defined" => "3",
                        _ => panic!("unexpected diagnostic"),
                    })
                    .collect::<String>();
                let found: Vec<_> = schedule.definitions.iter().map(|e| e.0.0).collect();
                println!("{} {} {} {found:?} {missing}", u8::from(a), u8::from(b), schedule.events.len());
            }
        }
        lib.archive_mode = None;
        for name in ["x", "weak", "bss", "zero", "tls", "function", "ifunc", "missing"] {
            let n = name.as_bytes();
            let mut res = fixture(&storage);
            let id = intern_extra(&mut res.shards, &mut res.globals, keys, n);
            for mask in 0usize..32 {
                let bit = |i: usize| mask & (1 << i) != 0;
                let g = &mut res.globals[id.index()];
                g.def = definition(if bit(3) { 9 } else { 4 });
                g.visibility = (mask & 3) as u8;
                res.positional_history.clear();
                if bit(4) {
                    res.positional_history.push(PositionalHistory::CommonDefinition { global: id, copy_alignment: 0 });
                }
                lib.common_checked = bit(2);
                let mut state = DemandState::default();
                collect_nonpositional_common(par, std::slice::from_ref(&lib), &res, &mut state);
                let common = state.unresolved.get(n).is_some_and(|d| d.common);
                let prior = state.common_providers.get(n);
                assert!(prior.is_none_or(|x| x.index() == 0));
                println!(
                    "{} {} {}",
                    u8::from(common),
                    u8::from(state.available_regular_defs.contains(n)),
                    u8::from(prior.is_some())
                );
            }
        }

        for name in ["x", "weak"] {
            let n = name.as_bytes();
            for bits in 0usize..512 {
                let bit = |i: usize| bits & (1 << i) != 0;
                lib.archive_mode = bit(4).then_some(false);
                let dso = &lib;
                let index = 0usize;
                let already_available = bit(5);
                // ANSWERS
                let providers = [None, Some(DsoId::from_u32(0)), Some(DsoId::from_u32(1))];
                let demand =
                    Demand { regular: bit(0), archive: bit(1), dso: bit(2), common: bit(3), regular_diagnostic: false };
                let sym = dso.definition(n).unwrap();
                let ans = providers.map(|p| u8::from(answers(&demand, sym, p.as_ref())));
                println!("{}{}{}", ans[0], ans[1], ans[2]);
                let before = if bit(8) { InputBoundary::End } else { InputBoundary::At(2) };
                for event in [
                    RegularEvent::Demand(n, false),
                    RegularEvent::Demand(n, true),
                    RegularEvent::Definition(n),
                    RegularEvent::WeakDefinition(n),
                    RegularEvent::ScriptDefinition(n),
                    RegularEvent::CommonDefinition(n),
                ] {
                    let mut state = DemandState::default();
                    state.strong_regular_defs = Some(Default::default());
                    if bit(4) {
                        state.available_regular_defs.insert(n);
                    }
                    if bit(5) {
                        state.strong_regular_defs.as_mut().unwrap().insert(n);
                    }
                    if bit(6) {
                        state.used_dsos.insert(DsoId::from_u32(0));
                    }
                    state.unresolved.insert(
                        n,
                        Demand {
                            regular: bit(0),
                            archive: bit(1),
                            dso: bit(2),
                            common: bit(3),
                            regular_diagnostic: bit(7),
                        },
                    );
                    let mut schedule = RegularSchedule::default();
                    schedule.events.push((2, event));
                    bald_par::Par::enter(|par| {
                        apply_regular_before(par, before, std::slice::from_ref(&lib), &mut state, &mut schedule);
                    });
                    let f = state.unresolved.remove(n).unwrap_or_default();
                    let flags = [
                        f.regular,
                        f.archive,
                        f.dso,
                        f.common,
                        f.regular_diagnostic,
                        state.available_regular_defs.contains(n),
                        state.strong_regular_defs.unwrap().contains(n),
                    ];
                    println!("{} {}", schedule.next, flags.into_iter().fold(0, |v, b| 2 * v + u32::from(b)));
                }
            }
        }
        let mut res = fixture(&storage);
        for (name, k) in [(root, 9), (b"__ehdr_start".as_slice(), 5)] {
            let id = intern_extra(&mut res.shards, &mut res.globals, keys, name);
            res.globals[id.index()].def = definition(k);
        }
        let recovery = Diagnostics::default();
        recovery.silence();
        recovery.allow_recovered_errors();
        for bits in 0usize..256 {
            use bald_args_elf::{ElfArgs, OutputKind, ScriptArgs};
            let bit = |i: usize| bits & (1 << i) != 0;
            let mut args = ElfArgs {
                output_kind: if bit(3) { OutputKind::Relocatable } else { OutputKind::Shared },
                layout: Default::default(),
                linking: Default::default(),
                dynamic: Default::default(),
                diagnostics: Default::default(),
                optimization: Default::default(),
                script: ScriptArgs {
                    script_position: None,
                    script_group: 0,
                    startup_declared: false,
                    cli_script_order: None,
                    script_sections: None,
                    script_targets: vec![],
                    format_events: vec![],
                    input_format_events: vec![],
                    script_output_arch: None,
                    force_group_allocation: false,
                    literal_input_mode: None,
                    defsyms_only: false,
                    search_dirs: vec![],
                    replaces_default_script: false,
                },
            };
            for (i, name) in ["x", "__ehdr_start", "lost"].into_iter().enumerate() {
                if bit(i) {
                    args.dynamic.require_defined.push(name.to_owned());
                }
            }
            if bit(4) {
                args.dynamic.defsyms.push(("__ehdr_start".into(), 1));
            }
            if bit(5) {
                args.dynamic.defsym_aliases.push(("__ehdr_start".into(), "x".into()));
            }
            let libs = std::slice::from_ref(&lib);
            let req = required::RequiredSymbols::new(&args, libs);
            if bit(6)
                && let Some(used) = req.providers()
            {
                used.with(|ds| ds.push(DsoId::from_u32(0)));
            }
            let diag = if bit(7) { &recovery } else { &diag };
            let result =
                required::check(req.early(), &res, false, |_| false, diag).and_then(|_| req.finish(&res, libs, diag));
            println!("{} {} {}", req.early().len(), u8::from(req.providers().is_some()), u8::from(result.is_ok()));
        }
    });
}
