use anyhow::{Context, Result, bail};
use serde_json::Value;

use crate::MachoDylib;
use crate::yaml::{Names, record, target};
use bald_macho_tbd_json_schema::values::entries;
use bald_macho_tbd_json_schema::{install_name, validate_library_for_arch, version};

pub(crate) fn parse<const EXPORTS: bool>(
    text: &str,
    arch: Option<&str>,
    keep: &dyn Fn(&[u8]) -> bool,
    implicit: bool,
) -> Result<MachoDylib> {
    let value = serde_json::from_str(text).context("invalid JSON")?;
    parse_value::<EXPORTS, true>(&value, arch, keep, implicit)
}

pub(crate) fn parse_value<const EXPORTS: bool, const JSON: bool>(
    root: &Value,
    arch: Option<&str>,
    keep: &dyn Fn(&[u8]) -> bool,
    implicit: bool,
) -> Result<MachoDylib> {
    if root.get("tapi_tbd_version").and_then(Value::as_u64) != Some(5) {
        bail!("unsupported tapi_tbd_version");
    }
    let main = root.get("main_library").context("no main_library")?;
    install_name(main).context("invalid install_names/name section")?;
    // Every library has to be valid, whether it is for the link or not.
    for library in std::iter::once(main).chain(entries(root, "libraries")) {
        version(library, "compatibility_versions")?;
        version(library, "current_versions")?;
        if JSON {
            validate_library_for_arch(library, arch)?;
        }
    }
    let want = arch.map(|arch| target(arch, implicit));
    bald_macho_tbd_lines::tree::read::<JSON, _>(root, want.as_ref(), &Names::<EXPORTS>(keep))
        .map(record)
        .with_context(|| format!("text stub is incompatible with architecture {}", arch.unwrap_or_default()))
}
