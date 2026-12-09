//! Which explicit `.symver` versions are defaults, once the checks ran.
use bald_input_types::GlobalId;
use bald_layout_dyn_common::split_symver;
use bald_resolve_types::Resolution;
use bald_version_script::{ExportNodes, VersionScript};
use rustc_hash::FxHashMap;

/// `.symver foo_base, foo@` binds the base version without making it the
/// default: versym 1 with the hidden bit, as GNU ld writes, so that lookups
/// of a named version never take it (GNU ld PR 33673). The checks see only
/// named versions, so these are set aside and put back by [`settle_defaults`].
pub fn hidden_base_versions(explicit_ver: &FxHashMap<GlobalId, (Vec<u8>, bool)>) -> Vec<GlobalId> {
    explicit_ver.iter().filter(|(_, (version, default))| version.is_empty() && !default).map(|(&id, _)| id).collect()
}

/// Puts back the [`hidden_base_versions`], then gives one name one default
/// version (GNU ld PR 34550): when `foo@@V` is exported, a separate plain
/// `foo` the script puts in another node W is exported as the non-default
/// `foo@W`.
pub fn settle_defaults(
    resolution: &Resolution,
    script: Option<&VersionScript>,
    export_node: &ExportNodes,
    explicit_ver: &mut FxHashMap<GlobalId, (Vec<u8>, bool)>,
    hidden_base: Vec<GlobalId>,
) {
    for id in hidden_base {
        explicit_ver.insert(id, (Vec::new(), false));
    }
    if let Some(script) = script {
        demote_plain_defaults(resolution, script, export_node, explicit_ver);
    }
}

#[cold]
fn demote_plain_defaults(
    resolution: &Resolution,
    script: &VersionScript,
    export_node: &ExportNodes,
    explicit_ver: &mut FxHashMap<GlobalId, (Vec<u8>, bool)>,
) {
    let demoted: Vec<(GlobalId, Vec<u8>)> = explicit_ver
        .iter()
        .filter(|(_, (_, default))| *default)
        .filter_map(|(&id, (version, _))| {
            let base = split_symver(resolution.globals.at(id.index()).name()).0;
            let plain =
                resolution.lookup_idx(base).filter(|&plain| plain != id && !explicit_ver.contains_key(&plain))?;
            let node = script.nodes[export_node.get(plain.index())?].name()?;
            (node.as_ref() as &[u8] != version.as_slice()).then(|| (plain, node.to_vec()))
        })
        .collect();
    for (plain, node) in demoted {
        explicit_ver.insert(plain, (node, false));
    }
}
