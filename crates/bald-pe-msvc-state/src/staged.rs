//! Reuse LINK's generated object on explicit, self-contained release links.
//! Rebuild the PE normally. A cache miss must still use the selected LINK.
use bald_c2_artifacts::{Artifact, memo, open, stream};
use bald_c2_symbols::reuse::IndexKey;
use bald_pe_driver_types::LinkRequest;
use std::path::Path;
use std::process::Command;
use twox_hash::XxHash3_128;

pub struct Replay {
    pub object: Artifact,
    _inputs: IndexKey,
    _tools: Vec<std::fs::File>,
}

fn field(hash: &mut XxHash3_128, data: &[u8]) {
    hash.write(&(data.len() as u64).to_le_bytes());
    hash.write(data);
}

pub fn prepare(request: &LinkRequest<'_, '_>, cmd: &Command, response: &str, inputs: &[&[u8]]) -> Option<Replay> {
    let pe = request.options;
    let base = Path::new(pe.msvc_link_cache.as_deref()?);
    // No ambient libraries, archive selection, debug side outputs or
    // profile mutation. Unknown IR producers and unpinnable PDBs miss.
    if !cfg!(windows)
        || !pe.no_default_libraries
        || !pe.repro
        || pe.msvc_cache_disabled
        || pe.debug
        || pe.msvc_profile.is_some()
        || pe.msvc_ltcg_out.is_some()
        || pe.msvc_incremental_codegen
        || pe.msvc_ltcg_off
        || base == Path::new("0")
        || request.common.shared
        || pe.vfs_overlay.is_some()
        || !inputs.iter().all(|data| bald_coff_archive::is_msvc_gl(data))
    {
        return None;
    }
    let link = Path::new(cmd.get_program());
    if !link.file_name()?.eq_ignore_ascii_case("link.exe") {
        return None;
    }
    let mut hash = XxHash3_128::new();
    field(&mut hash, link.as_os_str().as_encoded_bytes());
    let mut guards = Vec::new();
    for (file, role) in [
        (link.to_owned(), "mslink"),
        (link.with_file_name("c2.dll"), "msc2"),
        (link.with_file_name("mspdbcore.dll"), "mspdbcore"),
    ] {
        let mut guard = open(&file)?;
        if !bald_output_stage::reusable_handle(&guard) {
            return None;
        }
        let digest = memo(&mut guard, Some(base), role, |f| stream(f, f.metadata().ok()?.len(), 256 * 1024))?;
        hash.write(&digest);
        guards.push(guard);
    }
    for arg in cmd.get_args() {
        field(&mut hash, arg.as_encoded_bytes());
    }
    field(&mut hash, response.as_bytes());
    let key = IndexKey::new(inputs, Default::default());
    for member in &key.members {
        hash.write(member.as_ref()?);
    }
    let mut path = base.to_owned();
    path.add_extension("mslinkobj");
    let object = Artifact { path, magic: b"BLINK001", key: hash.finish_128().to_le_bytes() };
    Some(Replay { object, _inputs: key, _tools: guards })
}
