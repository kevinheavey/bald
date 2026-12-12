#![forbid(clippy::pub_use)]
use anyhow::{Result, bail};
use bald_input_elf32 as elf32;
use bald_input_expansion_group::RawGroup;
use bald_input_load::InputContext;
use bald_input_types::RawInput;
use std::path::Path;
#[expect(clippy::too_many_arguments, reason = "the library's inputs and the Par its parse runs on")]
pub fn expand_shared_object<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: (&'link str, Option<&'link Path>),
    dso_name: Option<&'link [u8]>,
    (as_needed, copy_needed): (bool, bool),
    data: &'link [u8],
    static_mode: bool,
    (rank, grouped): (u32, bool),
) -> Result<RawGroup<'link>> {
    let dso =
        shared_object(par, context, path, dso_name, (as_needed, copy_needed), data, static_mode, (rank, grouped))?;
    Ok(RawGroup::One(RawInput::Dso(dso), 0))
}

/// Parse just the DSO, so archive expansion can attach its own archive mode.
#[expect(clippy::too_many_arguments, reason = "the library's inputs and the Par its parse runs on")]
pub fn shared_object<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: (&'link str, Option<&'link Path>),
    dso_name: Option<&'link [u8]>,
    (as_needed, copy_needed): (bool, bool),
    data: &'link [u8],
    static_mode: bool,
    (rank, grouped): (u32, bool),
) -> Result<Box<bald_dynamic::SharedObject<'link>>> {
    let (path, native) = path;
    let storage = context.storage();
    if static_mode {
        bail!("attempted static link of dynamic object `{path}`");
    }
    let mut dso = {
        let data = if elf32::needs_transcoding(data) { elf32::transcode(par, storage, path, data)? } else { data };
        bald_dynamic::SharedObject::parse_with_policy(
            par,
            storage,
            path.to_string(),
            dso_name.unwrap_or(path.as_bytes()),
            data,
            as_needed,
            context.lld(),
        )
    }?;
    if !context.lld() && !dso.has_section_headers() {
        bail!("{path}: file in wrong format (no section headers)");
    }
    if !context.lld() && dso.is_pie {
        bail!("cannot use executable file '{path}' as input to a link");
    }
    if context.wraps_shared_references() {
        for reference in &mut dso.refs {
            if !reference.versioned {
                reference.name = context.shared_reference(reference.name);
            }
        }
        for (name, version) in &mut dso.strong_undefs {
            if version.is_none() {
                *name = context.shared_reference(name);
            }
        }
    }
    dso.copy_needed = copy_needed;
    (dso.rank, dso.grouped) = (rank, grouped);
    if let Some(native) = native {
        context.native_sources().note(dso.source_identity(), &dso.name, native);
    }
    Ok(Box::new(dso))
}
