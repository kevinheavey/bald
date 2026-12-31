//! A dependency can be re-exported without appearing in any executable
//! body. Compare the resolved namespace of each module as well as MIR.
use super::{Callbacks, Compilation, Compiler, DefKind, Res, TyCtxt, hir::def_id::CRATE_DEF_ID};
use rustc_middle::ty::Visibility;

pub struct Inspect;

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let mut entries = Vec::new();
        for &k in tcx.crates(()) {
            entries.push(format!("dependency\t{}\t{:?}", tcx.crate_name(k), tcx.def_path_hash(k.as_def_id())));
        }
        let modules = tcx.hir_free_items().filter_map(|item| {
            let id = item.owner_id.def_id;
            (tcx.def_kind(id) == DefKind::Mod).then_some(id)
        });
        for module in std::iter::once(CRATE_DEF_ID).chain(modules) {
            for child in tcx.module_children_local(module) {
                let visibility = match child.vis {
                    Visibility::Public => String::from("pub"),
                    Visibility::Restricted(id) if id.is_crate_root() => String::from("crate"),
                    Visibility::Restricted(id) => format!("{:?}", tcx.def_path_hash(id.into())),
                };
                let name = child.ident.name;
                let Res::Def(kind, id) = child.res else {
                    entries.push(format!(
                        "other\t{:?}\t{name}\t{visibility}\t{:?}",
                        tcx.def_path_hash(module.to_def_id()),
                        child.res
                    ));
                    continue;
                };
                if module == CRATE_DEF_ID && kind == DefKind::Mod && id.is_crate_root() && !id.is_local() {
                    entries.push(format!(
                        "root\t{name}\t{visibility}\t{}\t{:?}",
                        tcx.crate_name(id.krate),
                        tcx.def_path_hash(id)
                    ));
                } else {
                    entries.push(format!(
                        "member\t{:?}\t{name}\t{visibility}\t{kind:?}\t{:?}",
                        tcx.def_path_hash(module.to_def_id()),
                        tcx.def_path_hash(id)
                    ));
                }
            }
        }
        entries.sort();
        for entry in entries {
            println!("{entry}")
        }
        println!("bindings-complete");
        Compilation::Stop
    }
}
