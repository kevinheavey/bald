//! A narrow, post-selection image proof for deterministic CLI links.
//! Never bypass input loading, profile merging, C2 validation or extraction.
use bald_c2_artifacts::Artifact;
use bald_pe_driver_types::{LinkRequest, LoadedInputs};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

pub struct Image {
    proof: Artifact,
    paths: Vec<PathBuf>,
}

fn field(hash: &mut XxHash3_128, bytes: &[u8]) {
    hash.write(&(bytes.len() as u64).to_le_bytes());
    hash.write(bytes);
}

fn digest(path: &Path) -> Option<[u8; 16]> {
    let meta = std::fs::symlink_metadata(path).ok()?;
    if !meta.is_file() || meta.permissions().readonly() {
        return None;
    }
    #[cfg(unix)]
    if std::os::unix::fs::MetadataExt::nlink(&meta) != 1 {
        return None;
    }
    let mut file = bald_c2_artifacts::open(path)?;
    if !bald_output_stage::reusable_handle(&file) {
        return None;
    }
    bald_c2_artifacts::stream(&mut file, meta.len(), 256 * 1024)
}

impl Image {
    pub fn new(request: &LinkRequest<'_, '_>, loaded: &LoadedInputs<'_>) -> Option<Self> {
        let pe = request.options;
        let common = request.common;
        // Explicit named cache plus /Brepro opts in. Refuse any path whose
        // inputs, reports or destinations are outside the proof.
        let base = Path::new(common.cache.as_deref()?);
        if !pe.repro
            || !pe.msvc_c2
            || pe.msvc_ltcg.is_some()
            || pe.msvc_cache_disabled
            || base == Path::new("0")
            || loaded.msvc_ltcg.is_none()
            || !loaded.warnings.is_empty()
            || common.output != common.output_name
            || common.trace != 0
            || request.print_map
            || request.diagnostics.warnings() != 0
            || loaded.module_definition.is_some()
            || common.reproduce.is_some()
            || common.dependency_file.is_some()
            || common.time_trace.is_some()
            || !common.aux_files.is_empty()
            || !pe.manifest_inputs.is_empty()
            || pe.vfs_overlay.is_some()
            || !pe.natvis.is_empty()
            || !pe.pdb_streams.is_empty()
            || !pe.hashed_files.is_empty()
            || !pe.ifc_maps.is_empty()
            || pe.ifc_debug_records
            || pe.stub.is_some()
            || pe.section_layout.is_some()
            || !pe.order.is_empty()
            || pe.call_graph_order_file
            || pe.print_symbol_order.is_some()
            || pe.full_path_rsp.is_some()
            || pe.pdb_stripped.is_some()
            || !loaded.option_files.is_empty()
            || !loaded.type_server_inputs.is_empty()
            || !loaded.thin_paths.is_empty()
            || !loaded.implicit_assignments.is_empty()
            || request.script_sections.is_some()
            || (common.shared && pe.out_implib.is_none() && !pe.no_implib)
        {
            return None;
        }
        let mut hash = XxHash3_128::new();
        hash.write(b"Bald PE after LTCG v1");
        hash.write(
            &bald_c2_toolset::cache::Cache::new(
                request.output(),
                common.cache.as_deref(),
                loaded.objects.first()?.header.machine,
                true,
            )
            .identity()?,
        );
        match loaded.msvc_ltcg.as_ref()? {
            bald_coff_types::MsvcCodegen::Combined(index) => hash.write(&index.to_le_bytes()),
            bald_coff_types::MsvcCodegen::PerFile => return None,
        }
        for path in &loaded.paths {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
        }
        hash.write(&loaded.objects.len().to_le_bytes());
        let mut exe = bald_c2_artifacts::open(&std::env::current_exe().ok()?)?;
        hash.write(&bald_c2_artifacts::memo(&mut exe, Some(base), "c2linker", |file| {
            bald_c2_artifacts::stream(file, file.metadata().ok()?.len(), 256 * 1024)
        })?);
        if let Some((profile, path)) = pe.direct_profile(request.output()) {
            if profile.mode.training() {
                return None;
            }
            hash.write(&bald_c2_artifacts::profile::digest(&path, Some(base))?);
        }
        field(&mut hash, std::env::current_dir().ok()?.as_os_str().as_encoded_bytes());
        let args = request.command_line?;
        for arg in args {
            if let Some(option) = arg.strip_prefix(['/', '-']) {
                let key = option.split([':', '=']).next()?.to_ascii_lowercase();
                if !matches!(
                    key.as_str(),
                    "-flavor"
                        | "flavor"
                        | "-cache"
                        | "nologo"
                        | "time"
                        | "out"
                        | "machine"
                        | "nodefaultlib"
                        | "entry"
                        | "noentry"
                        | "subsystem"
                        | "ltcg"
                        | "brepro"
                        | "opt"
                        | "libpath"
                        | "defaultlib"
                        | "include"
                        | "start-lib"
                        | "end-lib"
                        | "wholearchive"
                        | "useprofile"
                        | "pgd"
                        | "map"
                        | "debug"
                        | "pdb"
                        | "implib"
                        | "dll"
                        | "export"
                        | "noimplib"
                        | "manifest"
                        | "incremental"
                        | "ltcgout"
                        | "guard"
                        | "dynamicbase"
                        | "nxcompat"
                        | "fixed"
                        | "largeaddressaware"
                ) {
                    return None;
                }
            }
            field(&mut hash, arg.as_bytes());
        }
        field(&mut hash, loaded.entry.as_bytes());
        hash.write(&[u8::from(loaded.msvc_weak)]);
        hash.write(&loaded.subsystem.unwrap_or_default().to_le_bytes());
        let mut servers = std::collections::BTreeMap::new();
        let mut paths = request.side_outputs();
        paths.insert(0, request.output().to_owned());
        for object in &loaded.objects {
            if object.lto_generated || object.is_light() {
                return None;
            }
            if pe.pdb.is_some() {
                let types = object.codeview_types().ok()?;
                if !types.is_empty() {
                    let candidates =
                        bald_pdb_type_server::type_server_search_paths(types, &object.name, request.output().parent())
                            .ok()?;
                    for path in candidates {
                        if *servers.entry(path.clone()).or_insert_with(|| path.is_file()) {
                            break;
                        }
                    }
                }
            }
            if object.directives().any(|(key, _)| {
                key.eq_ignore_ascii_case(b"manifestdependency")
                    || key.eq_ignore_ascii_case(b"export") && !pe.no_implib && pe.out_implib.is_none()
            }) {
                return None;
            }
            field(&mut hash, object.name.as_bytes());
            field(&mut hash, object.data);
            hash.write(&object.hotpatch_padding.to_le_bytes());
            field(
                &mut hash,
                &object
                    .selected_comdats
                    .iter()
                    .map(|v| match v {
                        None => 0,
                        Some(false) => 1,
                        Some(true) => 2,
                    })
                    .collect::<Vec<_>>(),
            );
        }
        hash.write(&loaded.imports.len().to_le_bytes());
        for import in &loaded.imports {
            hash.write(&import.machine.to_le_bytes());
            field(&mut hash, &import.dll);
            field(&mut hash, &import.name);
            field(&mut hash, &import.import_name);
            hash.write(&import.import_type.to_le_bytes());
            hash.write(&[import.name_type, u8::from(import.direct_dll)]);
            hash.write(&import.ordinal_or_hint.to_le_bytes());
            field(&mut hash, import.library.as_bytes());
            hash.write(&import.member.0.to_le_bytes());
            hash.write(&import.member.1.to_le_bytes());
        }
        for (path, data) in &loaded.resource_paths {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
            field(&mut hash, data);
        }
        if !loaded.explicit_exports.is_empty() && !pe.no_implib && pe.out_implib.is_none() {
            return None;
        }
        // Match the debug writer's search order. Hash negative probes too
        // so a newly available higher-priority server invalidates the proof.
        hash.write(&servers.len().to_le_bytes());
        for (path, found) in servers {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
            hash.write(&[u8::from(found)]);
            if found {
                let id = bald_output_stage::followed_identity(&path).ok()?;
                if paths.iter().any(|p| bald_output_stage::followed_identity(p).ok() == Some(id)) {
                    return None;
                }
                let mut server = bald_c2_artifacts::open(&path)?;
                let role = format!("c2imagepdb.{:032x}", XxHash3_128::oneshot(path.as_os_str().as_encoded_bytes()));
                hash.write(&bald_c2_artifacts::memo(&mut server, Some(base), &role, |file| {
                    bald_c2_artifacts::stream(file, file.metadata().ok()?.len(), 256 * 1024)
                })?);
            }
        }
        for path in &paths {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
        }
        let proof = Artifact {
            path: base.with_added_extension("c2image"),
            magic: b"BC2IMG01",
            key: hash.finish_128().to_le_bytes(),
        };
        if common.stats {
            eprintln!("pe-c2-image: eligible key={:032x}", u128::from_le_bytes(proof.key));
        }
        Some(Self { proof, paths })
    }

    fn outputs(&self) -> Option<Vec<u8>> {
        let mut bytes = Vec::new();
        for path in &self.paths {
            bytes.extend_from_slice(&digest(path)?);
        }
        Some(bytes)
    }

    pub fn hit(&self, par: &bald_par::Par, request: &LinkRequest<'_, '_>) -> bool {
        let Some(expected) = self.proof.read() else { return false };
        self.paths.iter().all(|path| request.output_transaction.check_artifact(par, path).is_ok())
            && self.outputs().as_ref() == Some(&expected)
    }

    pub fn record(self, request: &LinkRequest<'_, '_>) {
        if request.diagnostics.warnings() != 0 {
            return;
        }
        let path = self.proof.path.clone();
        // The PDB writer may still hold its writable mapping. Check
        // identities here and read only once the transaction closes it.
        let staged = self
            .paths
            .iter()
            .map(|p| bald_output_stage::entry_identity(&request.output_transaction.resolve(p)).ok())
            .collect::<Option<Vec<_>>>();
        let Some(staged) = staged else { return };
        let identity = std::sync::Arc::new(bald_par::Once::new());
        let saved = identity.clone();
        request.output_transaction.after_publish(
            move |_| {
                if let Some(outputs) = self.outputs()
                    && self
                        .paths
                        .iter()
                        .zip(staged)
                        .all(|(p, id)| bald_output_stage::entry_identity(p).ok() == Some(id))
                    && self.proof.save(&self.paths[0], &outputs).is_some()
                    && let Ok(id) = bald_output_stage::entry_identity(&self.proof.path)
                {
                    let _ = saved.set(id);
                }
            },
            move || {
                if let Some(&id) = identity.get() {
                    bald_output_stage::remove_if_same_file(&path, id);
                }
            },
        );
    }
}
