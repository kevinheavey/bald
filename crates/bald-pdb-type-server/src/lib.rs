pub mod ifc;
pub mod procedures;
pub mod type_server;
use bald_codeview_types as types;
use bald_pdb_msf::msf;

/// The GUID of the compiler PDB an object's types name (LF_TYPESERVER2), if
/// they name one.
pub fn type_server_guid(types: &[u8]) -> Option<[u8; 16]> {
    type_server::Dependency::parse(types).ok().flatten().map(|dependency| dependency.guid)
}

/// Candidate compiler PDB paths in the exact order used by type merging.
pub fn type_server_search_paths(
    types: &[u8],
    module: &str,
    output_dir: Option<&std::path::Path>,
) -> anyhow::Result<Vec<std::path::PathBuf>> {
    Ok(type_server::Dependency::parse(types)?.map_or_else(Vec::new, |d| d.search_paths(module, output_dir)))
}
