// The harness inserts the private retained_direct function from the workspace.
use bald_dynamic::SharedObject;
use bald_input_types::DsoId;
use bald_resolve_types::{Definition, DynamicSource, Global, StrongReference};
use rustc_hash::FxHashSet;

// RETAINED_DIRECT

fn encode(xs: &[DsoId]) -> usize {
    xs.iter().fold(0, |n, d| n * 10 + d.index() + 1)
}

fn main() {
    let files: Vec<_> = std::env::args().skip(1).map(|p| std::fs::read(p).unwrap()).collect();
    bald_par::Par::enter(|par| {
        let storage = bald_input_storage::LinkStorage::new();
        let dsos: Vec<_> = files
            .iter()
            .map(|bytes| SharedObject::parse(par, &storage, "fixture".into(), "fixture", bytes, false).unwrap())
            .collect();
        let ids = bald_layout_dyn_common::groups::identities(&dsos);
        for mask in 0..1usize << dsos.len() {
            let used = (0..dsos.len()).filter(|i| mask & (1 << i) != 0).map(DsoId::from_usize_unchecked).collect();
            let retained = retained_direct(&dsos, &used, &ids);
            println!("{} {}", encode(&ids), encode(&retained));
            for lld in [false, true] {
                for strong in [false, true] {
                    for previous in 0..=dsos.len() {
                        for name in ["f", "f@OLD", "f@CUR", "f@@CUR", "f@@OLD", "g", "missing", "ref"] {
                            let mut global = Global::undefined(name.as_bytes());
                            global.set_unresolved_type(6);
                            if strong {
                                global.set_strong_ref(Some(StrongReference::Forced));
                            }
                            if previous != 0 {
                                global.def = Definition::Dynamic {
                                    source: DynamicSource::provider(DsoId::from_usize_unchecked(previous - 1)),
                                    sym_type: 5,
                                    size: 73,
                                    weak: !strong,
                                };
                            }
                            let (src, kind, size) =
                                bald_dso_selection_policy::selected_metadata(&dsos, &global, &retained, lld);
                            println!("{} {kind} {size}", src.dso().map_or(0, |d| d.index() + 1));
                        }
                    }
                }
            }
        }
    });
}
