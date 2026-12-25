//! What the names that libraries mention mean for an executable.
use bald_dynamic::SharedObject;
use bald_input_types::GlobalId;
use bald_layout_dyn_common::split_symver;
use bald_resolve_types::Resolution;

/// The global that an executable exports because a library names it.
#[inline]
pub(crate) fn lookup_export(
    resolution: &Resolution<'_>,
    name: &[u8],
    script: Option<&bald_version_script::VersionScript>,
    lld: bool,
    dsos: &[SharedObject<'_>],
) -> Option<GlobalId> {
    let found = resolution.lookup_idx(name);
    match script {
        Some(script) if lld && found.is_none() => lookup_declared_version(resolution, name, script, dsos),
        _ => found,
    }
}

/// A declared output version alone does not bind an unloaded provider's reference.
#[inline(never)]
fn lookup_declared_version(
    resolution: &Resolution<'_>,
    name: &[u8],
    script: &bald_version_script::VersionScript,
    dsos: &[SharedObject<'_>],
) -> Option<GlobalId> {
    let (base, version) = split_symver(name);
    let (version, false) = version? else { return None };
    // The cheap tests first: most library keys name a version the script
    // does not declare, or a base nothing defines.
    script.node_named(version)?;
    let id = resolution.lookup_idx(base)?;
    if !dsos.iter().any(|dso| dso.definition(name).is_some()) {
        return None;
    }
    let global = &resolution.globals[id.index()];
    let matches = match split_symver(global.name()).1 {
        Some((bound, true)) => bound == version,
        None => matches!(script.classify(base), Some(bald_version_script::ExportVersion::Node(node))
                if script.nodes()[node].name().is_some_and(|bound| bound == version)),
        Some((_, false)) => false,
    };
    matches.then_some(id)
}
