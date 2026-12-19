//! Builds dynamic metadata for the layout-dyn-info tests and benchmark.
use bald_args_elf::HashStyle;
use bald_elf_types::Arch;
use bald_input_types::GlobalId;
use bald_layout_dyn_info::{DynInfoOptions, DynInfoRequest, build_dyn_info};
use bald_layout_dyn_select::{DynamicSelection, ImportFlags};
use bald_layout_script_types::OutSecs;
use bald_layout_types::{DynamicMetadata, GlobalSet};
use bald_resolve_types::Resolution;
use bald_version_script::ExportNodes;
use rustc_hash::{FxHashMap, FxHashSet};

pub fn build(
    resolution: &Resolution<'_>,
    order: &[GlobalId],
    flags: &ImportFlags,
    exports: &[GlobalId],
    style: HashStyle,
) -> DynamicMetadata {
    bald_test_support_par::par(|par| {
        build_dyn_info(
            par,
            DynInfoRequest {
                direct_sites: None,
                files: &[],
                dsos: &[],
                resolution,
                dso_name_globals: &[],
                outsecs: &mut OutSecs::default(),
                options: DynInfoOptions {
                    noinhibit_exec: false,
                    no_combreloc: false,
                    ignore_data_address_equality: false,
                    ignore_function_address_equality: false,
                    script: None,
                    dso_positions: &[],
                    arch: Arch::X86_64,
                    lld: false,
                    shared: false,
                    pie: false,
                    export_dynamic: !exports.is_empty(),
                    hash_style: style,
                    soname: None,
                    output_basename: "bench",
                    rpath: None,
                    legacy_rpath: false,
                    audit: None,
                    depaudit: None,
                    filter: &[],
                    auxiliary: &[],
                    version_script: None,
                    diagnostics: None,
                    replay_warning: None,
                },
                import_flags: flags,
                import_order: order,
                exports: exports.to_vec(),
                export_node: ExportNodes::default(),
                explicit_ver: FxHashMap::default(),
                preemptible: GlobalSet::default(),
                selection: DynamicSelection {
                    archive_order: None,
                    used_dsos: FxHashSet::default(),
                    dso_identities: Vec::new(),
                    retained_dsos: Vec::new(),
                    participating_naked: Vec::new(),
                    effective_dynamic: FxHashMap::default(),
                },
                relr_glibc: false,
                mark_plt: false,
            },
        )
    })
    .unwrap()
}
